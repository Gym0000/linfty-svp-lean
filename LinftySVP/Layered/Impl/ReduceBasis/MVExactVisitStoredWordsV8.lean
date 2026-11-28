import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFetchV8
import LinftySVP.Layered.Impl.ReduceBasis.MVRegisterRestore

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitWords
open Algorithm Structured Kit ArrayKernel RegisterBounds
open private Algorithm.bits_add_bound Algorithm.bits_sub_bound Algorithm.bits_mul_bound from LinftySVP.Algorithm.SpaceFromTime

/-- `bounded` records which direct registers may still contain the result
of an unrestricted multiplication. Its complement has the width invariant. -/
structure Tags where
  pending : ℕ := 0
  tiny : ℕ := 0
  deriving DecidableEq, Inhabited, Lean.ToExpr

def Tags.put (s : Tags) (i : ℕ) (v : Bool × Bool) := Tags.mk (changeBit s.pending i v.1) (changeBit s.tiny i v.2)
def Tags.join (s t : Tags) := Tags.mk (s.pending ||| t.pending) (s.tiny &&& t.tiny)
def Tags.supplies (s t : Tags) := s.join t == t

def Fits (X T : ℕ) (s : Tags) (u : Memory) := ∀ i,
  (s.pending.testBit i=false → bits (u i)≤X ∨ T<bits (u i)) ∧ (s.tiny.testBit i=true → bits (u i)≤3)

theorem fitsJoin {s t X T u} (h : Fits X T s u) (ok : s.supplies t=true) : Fits X T t u := by
  have eq : s.join t=t := beq_iff_eq.mp ok
  intro i
  constructor
  · intro clear; exact (h i).1 (by simpa [Tags.join,Nat.testBit_or,clear] using (congrArg (fun v : Tags => v.pending.testBit i) eq))
  · intro known; exact (h i).2 (by simpa [Tags.join,Nat.testBit_and,known] using (congrArg (fun v : Tags => v.tiny.testBit i) eq))

private theorem putFits {s X T i z u a b} (h : Fits X T s u)
    (bounded : a=false → bits z≤X) (tiny : b=true → bits z≤3) :
    Fits X T (s.put i (a,b)) (u.update i z) := by
  intro k
  by_cases eq : k=i
  · subst k; simpa [Tags.put,changeBit_test] using And.intro (fun e => Or.inl (b := T<bits z) (bounded e)) tiny
  · simpa [Tags.put,changeBit_test,Finsupp.update_apply,eq] using h k

def info (s : Tags) : Instr → Option (ℕ × (Bool × Bool))
  | .const d z => some (d,false,decide (bits z≤3))
  | .add d _ _ | .sub d _ _ | .ediv d _ _ | .emod d _ _ | .load d _ => some (d,false,false)
  | .mul d a b => some (d,!(s.tiny.testBit a || s.tiny.testBit b),false)
  | _ => none

def after (s : Tags) (o : Instr) := match info s o with
  | some (d,v) => s.put d v
  | none => s

def extra (X : ℕ) (u : Memory) : Instr → Prop
  | .load _ r => bits (u (u r).toNat)≤X
  | .store _ v => bits (u v)≤X
  | _ => True

theorem storedStep {s X T W H pc u} (h : Fits X T s u) (o : Instr)
    (raw : WordRAM.Compiler.InstructionBounds H W u o) (slack : W+3≤X)
    (ext : extra X u o) (noTinyStore : ∀ r v, o=.store r v → s.tiny.testBit (u r).toNat=false) :
    Fits X T (after s o) (o.exec pc u).2 := by
  cases o with
  | const d z =>
    exact putFits h (fun _ => by have := raw.2; omega) (fun small => of_decide_eq_true small)
  | add d a b =>
    obtain ⟨_,_,_,ha,hb⟩ := raw
    exact putFits h (fun _ => (Algorithm.bits_add_bound _ _ ha hb).trans (by omega)) (by simp)
  | sub d a b =>
    obtain ⟨_,_,_,ha,hb⟩ := raw
    exact putFits h (fun _ => (Algorithm.bits_sub_bound _ _ ha hb).trans (by omega)) (by simp)
  | mul d a b =>
    obtain ⟨_,_,_,ha,hb⟩ := raw
    apply putFits h _ (by simp)
    intro small
    have sum := Algorithm.bits_mul_bound (u a) (u b)
    rcases (by simpa only [Bool.not_eq_false',Bool.or_eq_true] using small : s.tiny.testBit a=true ∨ s.tiny.testBit b=true) with e|e
    · have := (h a).2 e; omega
    · have := (h b).2 e; omega
  | ediv d a b =>
    obtain ⟨_,_,_,ha,hb⟩ := raw
    have sm := Nat.size_le_size (Int.natAbs_ediv_le_natAbs (u a) (u b))
    exact putFits h (fun _ => (show bits (u a/u b)≤bits (u a) from sm).trans (by omega)) (by simp)
  | emod d a b =>
    obtain ⟨_,_,_,ha,hb⟩ := raw
    apply putFits h _ (by simp)
    intro _
    by_cases zero : u b=0
    · simpa [zero] using ha.trans (show W≤X by omega)
    · have mpos := Int.emod_nonneg (u a) zero
      have lt := Int.emod_lt (u a) zero
      exact (show bits (u a%u b)≤bits (u b) from (Nat.size_le_size (by omega))).trans (by omega)
  | load d r => exact putFits h (fun _ => ext) (by simp)
  | store r v =>
    intro k
    by_cases e : k=(u r).toNat
    · subst k
      refine ⟨fun _ => Or.inl (by simpa [FasterSVP.RAM.Instr.exec,extra] using ext),?_⟩
      simp [after,info,noTinyStore r v rfl]
    · simpa [after,info,FasterSVP.RAM.Instr.exec,Finsupp.update_apply,e] using h k
  | jmpPos _ _ | halt | randBit _ => exact h

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitWords
