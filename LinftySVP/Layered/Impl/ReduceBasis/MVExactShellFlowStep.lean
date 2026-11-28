import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellFlow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShellFlow
open Algorithm Structured Kit ArrayKernel RegisterBounds

def emitted (st : Stage) (s : Info) (d a b : ℕ) :=
  decide (st=.count ∧ d=209 ∧ a=209 ∧ b=161) && s.core.read 229 .positive && s.core.read 161 .nonneg

def value (st : Stage) (s : Info) : Instr → Value
  | .const _ x => literal x
  | .add _ a b => plus (s.core.read a) (s.core.read b)
  | .mul _ a b => RegisterBounds.times (s.core.read a) (s.core.read b)
  | .sub d a b => if emitted st s d a b then literal 258 else minus (s.core.read a) (s.core.read b)
  | .emod _ _ b => fun k => k==Bound.nonneg && s.core.read b .positive
  | _ => blank

def word (u : Memory) : Instr → ℤ
  | .const _ x => x
  | .add _ a b => u a+u b | .sub _ a b => u a-u b | .mul _ a b => u a*u b
  | .ediv _ a b => u a/u b | .emod _ a b => u a%u b | .load _ p => u (u p).toNat
  | _ => 0

def isZero : Instr → Bool | .const _ x => decide (x=0) | _ => false

private theorem value_sound {st : Stage} {s : Info} {u : Memory} (h : s.Holds u) (aux : st.Holds u) (o : Instr) :
    Valid (value st s o) (word u o) := by
  have rd := Facts.read_valid h.1
  cases o with
  | const d x => exact literal_valid x
  | add d a b => exact plus_valid (rd a) (rd b)
  | mul d a b => exact times_valid (rd a) (rd b)
  | sub d a b =>
    simp only [value,word]
    split
    next yes =>
      obtain ⟨⟨⟨rfl,rfl,rfl,rfl⟩,pos⟩,nonneg⟩ := (by
        simpa only [emitted,Bool.and_eq_true,decide_eq_true_eq] using yes)
      have count : 1≤u 229 := rd 229 .positive pos
      have extra := mul_nonneg (show 0≤u 229-1 by omega) (rd 161 .nonneg nonneg)
      rw [sub_mul,one_mul] at extra
      change 258+u 229*u 161≤u 209 at aux
      intro k hit
      cases k <;> simp [RegisterBounds.literal,Bound.holds] at hit ⊢ <;> omega
    next => exact minus_valid (rd _) (rd _)
  | emod d a b =>
    intro k hit
    obtain ⟨rfl,pos⟩ : k=.nonneg ∧ _ := by simpa only [value,Bool.and_eq_true,beq_iff_eq] using hit
    have divisor : 1≤u b := rd b .positive pos
    exact Int.emod_nonneg _ (by omega)
  | ediv | load | store | jmpPos | halt | randBit => exact blank_valid _

private theorem zero_sound (u : Memory) (o : Instr) (h : isZero o=true) : word u o=0 := by
  cases o <;> simp_all [isZero,word]

structure Edge where
  pc : ℕ
  lane : Bool
  info : Info
  deriving Inhabited

/-- Distinguish the live nullable winner and improvement branches until their last store. -/
def keepLane (pc : ℕ) := (3408≤pc && pc≤3866) || (4274≤pc && pc≤4780) || (4922≤pc && pc≤5712)

def edge (pc : ℕ) (lane : Bool) (s : Info) : Edge := ⟨pc,keepLane pc && lane,s⟩

def assign (pc : ℕ) (lane : Bool) (s : Info) (d : ℕ) (o : Instr) : Edge :=
  let v := value (Stage.atPC pc) s o
  edge (pc+1) (if d=146 ∨ d=194 then v .positive else lane) (s.put d v (isZero o))

def edges (pc : ℕ) (lane : Bool) (s : Info) (o : Instr) : List Edge :=
  match o with
  | .jmpPos r atYes =>
    (if s.zero.testBit r then [] else [edge atYes lane (s.onPos r)]) ++
    (if s.core.read r .positive then [] else [edge (pc+1) lane s])
  | .store _ _ => [edge (pc+1) lane s]
  | .halt | .randBit _ => []
  | _ => (directDest o).toList.map fun d => assign pc lane s d o

def allowed (pc : ℕ) (s : Info) (mask : ℕ) (o : Instr) :=
  match o with
  | .store p _ => s.core.read p .address || (Stage.atPC pc==Stage.marker && p==48)
  | .jmpPos r _ => decide (r≤256)
  | .halt => true
  | .randBit _ => false
  | _ => (directDest o).any fun d => !mask.testBit d

theorem store_high {pc s u mask o} (ok : allowed pc s mask o=true) (h : Info.Holds s u)
    (aux : (Stage.atPC pc).Holds u) (p r) (same : o=.store p r) : 256<(u p).toNat := by
  subst o
  rcases Bool.or_eq_true_iff.mp ok with high | tag
  · have bound : 258≤u p := Facts.read_valid h.1 p .address high
    omega
  · obtain ⟨stage,rfl⟩ : Stage.atPC pc=.marker ∧ p=48 := by simpa only [Bool.and_eq_true,beq_iff_eq] using tag
    rw [stage] at aux
    change 257≤u 48 at aux
    omega

private theorem store_info {s : Info} {u : Memory} (h : s.Holds u) {a : ℕ} (above : 256<a) (x : ℤ) :
    s.Holds (u.update a x) := by
  constructor
  · intro r low
    simpa [Finsupp.update_apply,show r≠a by omega] using h.1 r low
  · intro r low hit
    simpa [Finsupp.update_apply,show r≠a by omega] using h.2 r low hit

private theorem assignment {pc lane s u d o} (h : Info.Holds s u) (aux : (Stage.atPC pc).Holds u)
    (eq : o.exec pc u=(pc+1,u.update d (word u o))) :
    (assign pc lane s d o).pc=(o.exec pc u).1 ∧ (assign pc lane s d o).info.Holds (o.exec pc u).2 := by
  rw [eq]
  exact ⟨rfl,Info.write h d (value_sound h aux o) (zero_sound u o)⟩

theorem successor {pc lane s mask o u} (ok : allowed pc s mask o=true)
    (h : Info.Holds s u) (aux : (Stage.atPC pc).Holds u) (live : o≠.halt) :
    ∃ e∈edges pc lane s o, e.pc=(o.exec pc u).1 ∧ e.info.Holds (o.exec pc u).2 := by
  cases o with
  | jmpPos r dst =>
    have low : r≤256 := of_decide_eq_true ok
    by_cases on : 0<u r
    · have free : s.zero.testBit r=false := by
        cases zero : s.zero.testBit r
        · rfl
        · have := h.2 r low zero
          omega
      refine ⟨edge dst lane (s.onPos r),?_,?_,Info.pos h low on⟩
      · simp [edges,free]
      · simp [edge,FasterSVP.RAM.Instr.exec,on]
    · have free : s.core.read r .positive=false := by
        cases pos : s.core.read r .positive
        · rfl
        · have p : 1≤u r := Facts.read_valid h.1 r .positive pos
          omega
      refine ⟨edge (pc+1) lane s,?_,?_,h⟩
      · simp [edges,free]
      · simp [edge,FasterSVP.RAM.Instr.exec,on]
  | store p r =>
    exact ⟨_,List.mem_cons_self,rfl,store_info h (store_high ok h aux p r rfl) (u r)⟩
  | const d x | add d a b | sub d a b | mul d a b | ediv d a b | emod d a b | load d p =>
    exact ⟨_,List.mem_cons_self,assignment (d := d) h aux rfl⟩
  | halt | randBit => contradiction

theorem frame_step {pc s mask o u i} (ok : allowed pc s mask o=true)
    (h : Info.Holds s u) (aux : (Stage.atPC pc).Holds u) (lo : i≤256) (protectedWord : mask.testBit i=true) :
    (o.exec pc u).2 i=u i := by
  apply exec_keep
  · intro d pd eq
    subst d
    cases o <;> simp_all [directDest,allowed]
  · intro p r hit
    have := store_high ok h aux p r hit; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShellFlow
