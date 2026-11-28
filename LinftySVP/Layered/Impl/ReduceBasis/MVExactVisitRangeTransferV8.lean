import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitRangeFactsV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
open Algorithm Structured Kit ArrayKernel RegisterBounds

inductive Stamp | any | offset (n : ℕ) | field (n : ℕ)
  deriving DecidableEq, Inhabited, Lean.ToExpr

def Stamp.Holds (fp : ℕ) (u : Memory) : Stamp → Prop
  | .any => True
  | .offset n => u 155=n
  | .field n => u 155=(fp+n : ℕ)

def afterStamp (tag : Stamp) : Instr → Stamp
  | .const 155 z => if 0≤z then .offset z.toNat else .any
  | .add 155 3 155 => match tag with | .offset n => .field n | _ => .any
  | _ => .any

theorem afterStamp_ok {fp u pc} {tag : Stamp} (h : tag.Holds fp u) (base : u 3=fp) (o : Instr) :
    (afterStamp tag o).Holds fp (o.exec pc u).2 := by
  cases o <;> try (solve | simp [afterStamp,Stamp.Holds])
  case const d z =>
    by_cases hd : d=155
    · subst d; by_cases hz : 0≤z <;> simp [afterStamp,hz,Stamp.Holds,FasterSVP.RAM.Instr.exec]
    · simp [afterStamp,hd,Stamp.Holds]
  case add d a b =>
    by_cases hd : d=155 <;> by_cases ha : a=3 <;> by_cases hb : b=155 <;>
      simp_all [afterStamp,Stamp.Holds,FasterSVP.RAM.Instr.exec]
    cases tag <;> simp_all [Stamp.Holds]

def virtualSlot (tag : Stamp) : Option ℕ := match tag with | .field n => some (257+n) | _ => none

def regMark (s : Marks) (d : ℕ) := if d≤256 then s.get d else unmarked
theorem regValid {fp s u} (h : Holds fp s u) (d : ℕ) : ValidMark (fp+96) (regMark s d) (u d) := by
  by_cases h' : d≤256
  · simpa [regMark,h',loc] using h d (by omega)
  · simpa [regMark,h'] using valid_empty (fp+96) (u d)

def resultMark (s : Marks) (tag : Stamp) : Instr → Option (ℕ × Mark)
  | .const d z => some (d,lit z)
  | .add d a b => some (d,sum (regMark s a) (regMark s b))
  | .sub d a b => some (d,diff (regMark s a) (regMark s b))
  | .mul d a b => some (d,product (regMark s a) (regMark s b))
  | .ediv d _ _ | .emod d _ _ => some (d,unmarked)
  | .load d r => some (d,if r=155 then (virtualSlot tag).elim unmarked s.get else unmarked)
  | .store r a => if r=155 then (virtualSlot tag).map fun k => (k,regMark s a) else none
  | _ => none

def directOK (d : ℕ) := decide (d≤256 ∧ d≠3)
def fieldOK (tag : Stamp) := (virtualSlot tag).any fun k => decide (k<337 ∧ k≠258 ∧ k≠267 ∧ k≠261)
def allowed (pc : ℕ) (s : Marks) (tag : Stamp) : Instr → Bool
  | .load d r => directOK d && (decide (pc=5560) || (regMark s r).1 .address) &&
      (r != 155 || fieldOKRead tag)
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _ => directOK d
  | .store p _ => if p=155 then fieldOK tag else (regMark s p).2 || (decide (pc=7875) && (regMark s p).1 .address)
  | .jmpPos r _ => decide (r≤256)
  | .randBit _ | .halt => false
where fieldOKRead (tag : Stamp) := (virtualSlot tag).any fun k => decide (k<337)

/-- Erase facts about frame slots once the final output copy has started. -/
def regsOnly (s : Marks) : Marks :=
  let mask := 2^257-1
  ⟨Facts.ofMask (fun b => s.core.mask b &&& mask),s.scratch &&& mask⟩

theorem regsOnly_ok {fp s u p z} (h : Holds fp s u) (hp : 257≤p) : Holds fp (regsOnly s) (u.update p z) := by
  intro i hi
  by_cases low : i<257
  · have hv := h i hi
    have eq : (u.update p z) (loc fp i)=u (loc fp i) := by simp [loc,show i≤256 by omega,Finsupp.update_apply,show i≠p by omega]
    rw [eq]
    refine ⟨fun b hit => hv.1 _ ?_,fun hit => hv.2 ?_⟩
    · simpa [Marks.get,regsOnly,Facts.get,Nat.testBit_and,Nat.testBit_two_pow_sub_one,low] using hit
    · simpa [Marks.get,regsOnly,Nat.testBit_and,Nat.testBit_two_pow_sub_one,low] using hit
  · simp [ValidMark,Valid,Marks.get,regsOnly,Facts.get,Nat.testBit_and,Nat.testBit_two_pow_sub_one,low]

def nextMarks (pc : ℕ) (s : Marks) (tag : Stamp) (o : Instr) :=
  match resultMark s tag o with
  | some (k,v) => s.set k v
  | none => if pc=7875 then regsOnly s else s

/-- The two non-frame input planes and the frame-pointer register are below
all scratch stores. The last copy has its own output counter. -/
def AccessAt (fp pc : ℕ) (u : Memory) : Instr → Prop
  | .load _ r => pc=5560 ∨ 258≤u r
  | .store r _ => (∃ n, n<80 ∧ n≠1 ∧ n≠4 ∧ n≠10 ∧ (u r).toNat=fp+n) ∨
      fp+96≤(u r).toNat ∨ pc=7875 ∧ 258≤u r
  | _ => True

theorem local_access {pc s fp u tag} (hi : 257<fp) (h : Holds fp s u) (t : Stamp.Holds fp u tag)
    (o : Instr) (ok : allowed pc s tag o=true) : AccessAt fp pc u o := by
  cases o <;> try trivial
  case load d r =>
    rcases Bool.or_eq_true_iff.mp ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2) with eq|p
    · exact Or.inl (of_decide_eq_true eq)
    · exact Or.inr ((regValid h r).1 .address p)
  case store r a =>
    by_cases e : r=155
    · subst r
      cases tag <;> simp_all [allowed,fieldOK,virtualSlot,Option.any,Stamp.Holds,AccessAt]
      rename_i n
      exact Or.inl ⟨n,by omega,by omega,by omega,by omega,rfl⟩
    · change (if r=155 then fieldOK tag else (regMark s r).2 || (decide (pc=7875) && (regMark s r).1 .address))=true at ok
      simp only [e,ite_false,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases ok with wide|⟨endAt,high⟩
      · have lo := (regValid h r).2 wide; exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr ⟨endAt,(regValid h r).1 .address high⟩)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
