import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerMachine

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
open Algorithm

def possibleYes (v : Value) := match v.tag with
  | .literal z => decide (0<z)
  | _ => true

def possibleNo (v : Value) := decide (v.floor.order<2)

def onYes (v : Value) : Value :=
  {v with floor := if v.nullable then .scratch else if v.floor.order<2 then .positive else v.floor}

theorem yes_valid {fp : ℕ} {v : Value} {z : ℤ} (h : v.Valid fp z) (pos : 0<z) :
    (onYes v).Valid fp z ∧ possibleYes v=true := by
  have tag := h.2.1
  refine ⟨⟨?_,h.2⟩,?_⟩
  · simp only [onYes]
    split
    · rename_i can
      exact (h.2.2 can).resolve_left (by omega)
    · split
      · change 1≤z; omega
      · exact h.1
  · unfold possibleYes
    split
    · rename_i k eq
      rw [eq] at tag
      exact decide_eq_true (tag ▸ pos)
    · rfl

theorem no_valid {fp : ℕ} (hi : 257<fp) {v : Value} {z : ℤ} (h : v.Valid fp z) (off : ¬0<z) :
    possibleNo v=true := by
  apply decide_eq_true
  by_contra! big
  have yes := Floor.weaken (b := .positive) hi big h.1
  change 1≤z at yes; omega

def resultValue (s : Row) : Instr → Value
  | .const _ z => literal z
  | .add _ a b => add (s.reg a) (s.reg b)
  | .sub _ a b => if a=b then literal 0 else sub (s.reg a) (s.reg b)
  | .mul _ a b => mul (s.reg a) (s.reg b)
  | .load _ p => fetched s p
  | _ => {}

def targetRow (s : Row) (o : Instr) := match o with
  | .const d _ | .add d .. | .sub d .. | .mul d .. | .ediv d .. | .emod d .. | .load d _ =>
      s.set d (resultValue s o)
  | .store p a => storeRow s p a
  | _ => s

def allowed (s : Row) : Instr → Bool
  | .const d _ | .add d .. | .sub d .. | .mul d .. | .ediv d .. | .emod d .. => decide (d≤256)
  | .load d p => decide (d≤256 ∧ 3≤(s.reg p).floor.order)
  | .store p _ => storeOK s p
  | .jmpPos r _ => decide (r≤256)
  | .randBit _ | .halt => false

def ptrHigh (u : Memory) : Instr → Prop
  | .load _ p | .store p _ => 257<(u p).toNat
  | _ => True

theorem effect {fp s m pc} (hi : 257<fp) (h : Row.Holds fp s m) (o : Instr) (ok : allowed s o=true) :
    ptrHigh m o ∧ Row.Holds fp (targetRow s o) (o.exec pc m).2 := by
  cases o with
  | const d z => exact ⟨trivial,write_reg hi h (of_decide_eq_true ok) (valid_literal fp z)⟩
  | add d a b => exact ⟨trivial,write_reg hi h (of_decide_eq_true ok) (valid_add hi (reg_valid h _) (reg_valid h _))⟩
  | mul d a b => exact ⟨trivial,write_reg hi h (of_decide_eq_true ok) (valid_mul hi (reg_valid h _) (reg_valid h _))⟩
  | sub d a b =>
    refine ⟨trivial,write_reg hi h (of_decide_eq_true ok) ?_⟩
    change (if a=b then literal 0 else _).Valid fp (m a-m b)
    split
    · rename_i eq; subst b; simpa using valid_literal fp 0
    · exact valid_sub hi (reg_valid h _) (reg_valid h _)
  | load d p =>
    obtain ⟨small,far⟩ := of_decide_eq_true ok
    have addr := Floor.weaken (b := .address) hi far (reg_valid h p).1
    exact ⟨by change 258 ≤ m p at addr; change 257<(m p).toNat; omega,write_reg hi h small (fetched_valid h p)⟩
  | store p a => exact (store_valid hi h p a ok).symm
  | ediv d a b | emod d a b => exact ⟨trivial,write_reg hi h (of_decide_eq_true ok) (valid_empty ..)⟩
  | jmpPos r target => exact ⟨trivial,h⟩
  | randBit _ | halt => contradiction

abbrev Table := ℕ → Row

def checkAt (table : Table) (pc : ℕ) (o : Instr) :=
  let s := table pc
  allowed s o && match o with
    | .jmpPos r dst =>
      (!possibleYes (s.reg r) || (s.set r (onYes (s.reg r))).supplies (table dst)) &&
        (!possibleNo (s.reg r) || s.supplies (table (pc+1)))
    | _ => (targetRow s o).supplies (table (pc+1))

theorem step_checked {fp m pc} (table : Table) (hi : 257<fp) (h : Row.Holds fp (table pc) m)
    (o : Instr) (ok : checkAt table pc o=true) :
    ptrHigh m o ∧ Row.Holds fp (table (o.exec pc m).1) (o.exec pc m).2 := by
  obtain ⟨legal,next⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨safe,post⟩ := effect (pc := pc) hi h o legal
  refine ⟨safe,?_⟩
  cases o with
  | jmpPos r dst =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp next
    change Row.Holds fp (table (if 0 < m r then dst else pc+1)) m
    split
    · rename_i pos
      obtain ⟨refined,on⟩ := yes_valid (reg_valid h r) pos
      apply row_weaken hi (same_reg hi h (of_decide_eq_true legal) refined)
      simpa only [on,Bool.not_true,Bool.false_or] using yes
    · rename_i off
      exact row_weaken hi h (by simpa only [(no_valid hi (reg_valid h r) off),Bool.not_true,Bool.false_or] using no)
  | halt | randBit _ => contradiction
  | _ => exact row_weaken hi post next

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
