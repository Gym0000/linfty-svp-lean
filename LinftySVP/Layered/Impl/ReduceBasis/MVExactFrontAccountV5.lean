import LinftySVP.Layered.Impl.ReduceBasis.MVExactPaidVisitsV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFrontDebitV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideMemory SlideSteps
open ConditionBank (code)
open ArrayAudit (facts)

def fullFrontCharge {m d} (B : Mat m d) (fee : ℕ → ℕ) :=
  2 + (startCharge B + (loopCharge fee 0 d + flatCharge B d)) +
    (inputFee B (conditioner B).out + (38+13*(conditioner B).calls.length))

theorem fullFrontCharge_eq {m d} (B : Mat m d) (fee : ℕ → ℕ) :
    fullFrontCharge B fee =
      (lll B).work + SlideLLL.wrapperFee m d + (∑ j ∈ Finset.range d, fee j) +
      199 + 64*d + 63*(conditioner B).calls.length + inputFee B (conditioner B).out := by
  simp only [fullFrontCharge,loopCharge_eq,flatCharge,startCharge,min_self,Nat.zero_add,conditioner]
  omega

theorem prefix_path_paid {m d} (p : ℕ) (B : Mat m d) (count top : ℕ) (fee : ℕ → ℕ)
    (hp : 257<p) (ad : SlideOracleV2.Admissible B) (boot : (startupArea (p+2*m*d) m d).hi ≤ top)
    (room : (visitExit p B count top).cursor ≤ top)
    (each : ∀ j < min d count, paidVisit p B count top j (fee j)) :
    PrefixPath p B count (visitExit p B count top) := by
  let fp := p+2*m*d
  let dir := (visitLayouts B fp (min d count)).cursor
  have lo : fp+96+2*(d*d) ≤ dir := (visitLayouts_ok B fp (min d count) (Nat.min_le_left ..)).cursor
  exact ⟨show 257<dir by omega,
    show fp+96+2*(d*d) ≤ dir+5*(conditionPrefix B count).calls.length by omega,
    uniformPaid (visit_prefix_paid p B count top fee hp ad boot room each)⟩

theorem front_count_of_visits {m d} (p : ℕ) (B : Mat m d) (top : ℕ) (fee : ℕ → ℕ)
    (hp : 257<p) (ad : SlideOracleV2.Admissible B) (boot : (startupArea (p+2*m*d) m d).hi ≤ top)
    (room : (visitExit p B d top).cursor ≤ top)
    (each : ∀ j < d, paidVisit p B d top j (fee j)) (u : Memory) (pre : Represents (facts (Rank.seed p B)) u) :
    Executed.count fullFront u ≤ fullFrontCharge B fee := by
  let l := visitExit p B d top
  let fp := p+2*m*d
  have visits : ∀ j < min d d, paidVisit p B d top j (fee j) := by simpa using each
  have path := prefix_path_paid p B d top fee hp ad boot room visits
  obtain ⟨b₁,run₁⟩ := exact_count_seed p B hp
  obtain ⟨b₂,run₂⟩ := visit_prefix_paid p B d top fee hp ad boot room visits
  obtain ⟨b₃,run₃⟩ := exact_inputs_uniform B (conditioner B) fp p l.directory l.cursor hp (by (dsimp [fp]; ring)) path.2.1 path.1
  let w := (b₁.join (b₂.join b₃)).window
  obtain ⟨h₁,h₂,h₃⟩ := Budget.fits_join.mp (b₁.join (b₂.join b₃)).fits_window |>.imp_right Budget.fits_join.mp
  obtain ⟨a,i,s₁,f₁,_,start⟩ := run₁ w h₁ u pre
  obtain ⟨b,j,s₂,f₂,_,prefixOut⟩ := run₂ w h₂ a start
  obtain ⟨v,k,s₃,f₃,_,_⟩ := run₃ w h₃ b prefixOut
  rw [Executed.of_steps (t := fullFront) (s₁.seq (s₂.seq s₃))]
  simp only [min_self,Nat.add_zero] at f₂
  dsimp only [fullFrontCharge]
  omega

/-- Fold the frozen model cost over the same descending ranks used in the execution. -/
theorem prefix_work_sum {m d} (B : Mat m d) (n : ℕ) (hn : n≤d) :
    (conditionPrefix B n).work = (lll B).work +
      ∑ j ∈ Finset.range n, (conditionAt B (conditionPrefix B j).out (d-j)).work := by
  induction n with
  | zero => simp [Condition.emptyPrefix B 0 (Or.inl rfl)]
  | succ n ih =>
    rw [prefix_succ B n (by omega),work_bind,ih (by omega),Finset.sum_range_succ,Nat.add_assoc]

theorem prefix_calls_sum {m d} (B : Mat m d) (n : ℕ) (hn : n≤d) :
    (conditionPrefix B n).calls.length = ∑ j ∈ Finset.range n, (childRun (visitDual B j)).calls.length := by
  induction n with
  | zero => simp [Condition.emptyPrefix B 0 (Or.inl rfl),LLL.calls_nil]
  | succ n ih =>
    rw [visit_calls B (by omega : n<d),List.length_append,ih (by omega),Finset.sum_range_succ]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
