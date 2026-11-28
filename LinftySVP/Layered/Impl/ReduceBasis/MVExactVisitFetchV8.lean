import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitRangeChartV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReadAgreement

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitAccess
open Algorithm Structured Kit ArrayKernel

def verifyRows (test : ℕ → Instr → Bool) : ℕ → Program → Bool
  | _,[] => true
  | pc,o::os => test pc o && verifyRows test (pc+1) os

theorem atFetch {test start} (P : Program) (check : verifyRows test start P=true) {pc o} (hit : P[pc]?=some o) :
    test (start+pc) o=true := by
  induction P generalizing start pc with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp check
    cases pc with
    | zero => obtain rfl : x=o := Option.some.inj hit; simpa using head
    | succ pc => simpa only [Nat.add_assoc,Nat.add_comm 1,Nat.succ_eq_add_one] using ih tail (pc := pc) (by simpa using hit)

theorem invariant {P : Program} {s : State} {I : ℕ → Memory → Prop}
    (quiet : P.all ShortBank.quiet=true) (start : I s.pc s.mem)
    (next : ∀ k a, a∈(run P k s).support → a.halted=false → I a.pc a.mem →
      ∀ o, P[a.pc]?=some o → I (o.exec a.pc a.mem).1 (o.exec a.pc a.mem).2) :
    ∀ k a, a∈(run P k s).support → I a.pc a.mem := by
  intro k
  induction k with
  | zero =>
    intro a h; obtain rfl := (PMF.mem_support_pure_iff _ _).mp h; exact start
  | succ k ih =>
    intro z hz
    rw [show k+1=k+(1:ℕ) from rfl,run_add] at hz
    obtain ⟨a,reached,step⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    rw [run_one] at step
    have h := ih a reached
    by_cases live : a.halted=false
    · cases fetch : P[a.pc]? with
      | none =>
        have st : Algorithm.step P a=PMF.pure {a with halted:=true} := by simp [Algorithm.step,FasterSVP.RAM.step,live,fetch]
        rw [st] at step; obtain rfl := (PMF.mem_support_pure_iff _ _).mp step; exact h
      | some i =>
        have q := List.all_eq_true.mp quiet i (List.mem_of_getElem? fetch)
        have det : i≠.halt ∧ ∀ r, i≠.randBit r := ⟨by rintro rfl; contradiction,by rintro r rfl; contradiction⟩
        rw [step_deterministic P a i live fetch det.1 det.2] at step
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp step
        exact next k a reached live h i fetch
    · have dead : a.halted=true := by cases h : a.halted <;> simp_all
      rw [show Algorithm.step P a=PMF.pure a by simp [Algorithm.step,FasterSVP.RAM.step,dead]] at step
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp step; exact h

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitAccess
