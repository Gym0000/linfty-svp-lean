import LinftySVP.Algorithm.Specification
import LinftySVP.Algorithm.Procedure
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Random.AdaptiveCoupling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring
import LinftySVP.Implementation.MachineRepresentation
import LinftySVP.Algorithm.Trial

/-!
# Sequential amplification with one incumbent

The laws below keep only a current state; they never return a list of samples.
They are reference probability laws, not a RAM implementation. The RAM loop,
norm comparison, input preservation and output serialization still require
charged procedures. The arithmetic resource lemma only absorbs an already
proved per-round time bound, and does not supply such a bound.
-/

noncomputable section

open scoped ENNReal Classical

namespace LinftySVP.Amplification

variable {α β : Type*}

theorem probability_add_compl (p : PMF α) (E : Set α) :
    p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  convert p.tsum_coe using 1
  apply tsum_congr
  intro a
  by_cases ha : a ∈ E <;> simp [Set.indicator, ha]

theorem probability_compl (p : PMF α) (E : Set α) :
    p.toOuterMeasure Eᶜ = 1 - p.toOuterMeasure E := by
  apply ENNReal.eq_sub_of_add_eq' (by simp)
  simpa [add_comm] using probability_add_compl p E

theorem two_thirds_add_one_third : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
  calc
    _ = (3 : ℝ≥0∞) * 3⁻¹ := by simp only [div_eq_mul_inv]; ring
    _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Reuse the public history-dependent law; a state can be just the incumbent. -/
abbrev sequential (kernel : ℕ → α → PMF α) (initial : α) (r : ℕ) : PMF α :=
  Random.adaptiveLaw kernel (PMF.pure initial) r

/-- A bound conditional on each preceding supported state is enough. Once
good, the next transition must stay good with probability one. -/
theorem sequential_failure_le (kernel : ℕ → α → PMF α) (initial : α)
    (Good : α → Prop) (q : ℝ≥0∞)
    (hstep : ∀ i a, a ∈ (sequential kernel initial i).support →
      (kernel i a).toOuterMeasure {b | ¬ Good b} ≤
        if Good a then 0 else q) (r : ℕ) :
    (sequential kernel initial r).toOuterMeasure {a | ¬ Good a} ≤ q ^ r := by
  induction r with
  | zero =>
    simp only [pow_zero]
    exact ((PMF.pure initial).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      (((PMF.pure initial).toOuterMeasure_apply_eq_one_iff Set.univ).mpr
        (Set.subset_univ _))
  | succ r ih =>
    change ((sequential kernel initial r).bind (kernel r)).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_bind_apply]
    calc
      _ ≤ ∑' a, sequential kernel initial r a * (if Good a then 0 else q) := by
        apply ENNReal.tsum_le_tsum
        intro a
        by_cases ha : a ∈ (sequential kernel initial r).support
        · exact mul_le_mul_of_nonneg_left (hstep r a ha) (by positivity)
        · simp [((sequential kernel initial r).apply_eq_zero_iff a).mpr ha]
      _ = (sequential kernel initial r).toOuterMeasure {a | ¬ Good a} * q := by
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro a
        by_cases h : Good a <;> simp [h, Set.indicator]
      _ ≤ q ^ r * q := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = q ^ (r + 1) := (pow_succ q r).symm

/-- Private fresh samples, with only the updated incumbent retained. -/
def independentKernel (sample : PMF β) (update : α → β → α) : ℕ → α → PMF α :=
  fun _ a => sample.map (update a)

theorem independent_failure_le (sample : PMF β) (update : α → β → α)
    (initial : α) (Good : α → Prop) (Hit : β → Prop)
    (hkeep : ∀ a b, Good a → Good (update a b))
    (hhit : ∀ a b, b ∈ sample.support → Hit b → Good (update a b))
    (q : ℝ≥0∞) (hfail : sample.toOuterMeasure {b | ¬ Hit b} ≤ q) (r : ℕ) :
    (sequential (independentKernel sample update) initial r).toOuterMeasure
      {a | ¬ Good a} ≤ q ^ r := by
  apply sequential_failure_le
  intro i a _
  rw [independentKernel, PMF.toOuterMeasure_map_apply]
  by_cases ha : Good a
  · simp only [ha, ite_true, nonpos_iff_eq_zero]
    apply (sample.toOuterMeasure_apply_eq_zero_iff _).mpr
    exact Set.disjoint_left.mpr fun b _ hb => hb (hkeep a b ha)
  · simp only [ha, ite_false]
    calc
      _ ≤ sample.toOuterMeasure {b | ¬ Hit b} := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        apply ENNReal.tsum_le_tsum
        intro b
        by_cases hb : b ∈ sample.support
        · by_cases h : Hit b
          · simp [Set.indicator, h, hhit a b hb h]
          · simp only [Set.indicator, Set.mem_ofPred_eq, h, not_false_eq_true, ite_true]
            split_ifs <;> simp
        · simp [(sample.apply_eq_zero_iff b).mpr hb, Set.indicator]
      _ ≤ q := hfail

/-- Exact infinity-norm comparison, used as a semantic update specification.
Both inputs must already be legal vectors in the same lattice. -/
def better {n : ℕ} (incumbent candidate : Fin n → ℚ) : Fin n → ℚ :=
  if infNorm candidate < infNorm incumbent then candidate else incumbent

theorem better_legal {n : ℕ} {B : RationalBasis n} {v w : Fin n → ℚ}
    (hv : v ∈ lattice B ∧ v ≠ 0) (hw : w ∈ lattice B ∧ w ≠ 0) :
    better v w ∈ lattice B ∧ better v w ≠ 0 := by
  unfold better
  split_ifs <;> assumption

theorem better_norm_le {n : ℕ} (v w : Fin n → ℚ) :
    infNorm (better v w) ≤ infNorm v ∧ infNorm (better v w) ≤ infNorm w := by
  unfold better
  split_ifs with h
  · exact ⟨h.le, le_rfl⟩
  · exact ⟨le_rfl, le_of_not_gt h⟩

theorem shortest_of_legal_norm_le {n : ℕ} {B : RationalBasis n} {v w : Fin n → ℚ}
    (hv : IsShortestInfinity B v) (hw : w ∈ lattice B ∧ w ≠ 0)
    (hle : infNorm w ≤ infNorm v) : IsShortestInfinity B w :=
  ⟨hw.1, hw.2, fun u hu hu0 => hle.trans (hv.2.2 u hu hu0)⟩

theorem better_preserves_shortest {n : ℕ} {B : RationalBasis n} {v w : Fin n → ℚ}
    (hv : IsShortestInfinity B v) (hw : w ∈ lattice B ∧ w ≠ 0) :
    IsShortestInfinity B (better v w) :=
  shortest_of_legal_norm_le hv (better_legal ⟨hv.1, hv.2.1⟩ hw)
    (better_norm_le v w).1

theorem better_accepts_shortest {n : ℕ} {B : RationalBasis n} {v w : Fin n → ℚ}
    (hv : v ∈ lattice B ∧ v ≠ 0) (hw : IsShortestInfinity B w) :
    IsShortestInfinity B (better v w) :=
  shortest_of_legal_norm_le hw (better_legal hv ⟨hw.1, hw.2.1⟩)
    (better_norm_le v w).2

/-- Legal candidates use the existing column lattice and nonzero predicate.
The subtype carries a proof; it performs no membership test or vector search. -/
abbrev Candidate {n : ℕ} (B : RationalBasis n) :=
  {v : Fin n → ℚ // v ∈ lattice B ∧ v ≠ 0}

def updateCandidate {n : ℕ} {B : RationalBasis n} (v : Candidate B) :
    Option (Candidate B) → Candidate B
  | none => v
  | some w => ⟨better v.1 w.1, better_legal v.2 w.2⟩

def hit {n : ℕ} {B : RationalBasis n} : Option (Candidate B) → Prop
  | none => False
  | some w => IsShortestInfinity B w.1

theorem updateCandidate_preserves_shortest {n : ℕ} {B : RationalBasis n}
    (v : Candidate B) (hv : IsShortestInfinity B v.1) (o : Option (Candidate B)) :
    IsShortestInfinity B (updateCandidate v o).1 := by
  cases o with
  | none => exact hv
  | some w => exact better_preserves_shortest hv w.2

theorem updateCandidate_accepts_shortest {n : ℕ} {B : RationalBasis n}
    (v : Candidate B) (o : Option (Candidate B)) (ho : hit o) :
    IsShortestInfinity B (updateCandidate v o).1 := by
  cases o with
  | none => exact False.elim ho
  | some w => exact better_accepts_shortest v.2 ho

/-- A single incumbent is the entire reference state. `none` trials are
allowed, and can never destroy an already found shortest vector. -/
def amplifiedLaw {n : ℕ} {B : RationalBasis n} (sample : PMF (Option (Candidate B)))
    (initial : Candidate B) (r : ℕ) : PMF (Candidate B) :=
  sequential (independentKernel sample updateCandidate) initial r

theorem amplified_failure_le {n : ℕ} {B : RationalBasis n}
    (sample : PMF (Option (Candidate B))) (initial : Candidate B)
    (hsuccess : (2 / 3 : ℝ≥0∞) ≤ sample.toOuterMeasure {o | hit o}) (r : ℕ) :
    (amplifiedLaw sample initial r).toOuterMeasure {v | ¬ IsShortestInfinity B v.1} ≤
      ((3 : ℝ≥0∞)⁻¹) ^ r := by
  apply independent_failure_le sample updateCandidate initial
    (fun v => IsShortestInfinity B v.1) hit
    (fun v o hv => updateCandidate_preserves_shortest v hv o)
    (fun v o _ ho => updateCandidate_accepts_shortest v o ho)
  have h : sample.toOuterMeasure {o | ¬ hit o} =
      1 - sample.toOuterMeasure {o | hit o} := probability_compl sample {o | hit o}
  rw [h]
  calc
    _ ≤ 1 - (2 / 3 : ℝ≥0∞) := tsub_le_tsub_left hsuccess 1
    _ = _ := by
      symm
      apply ENNReal.eq_sub_of_add_eq' (by simp)
      simpa only [one_div, add_comm] using two_thirds_add_one_third

/-- The prescribed mathematical repetition count. Computing a suitable counter
in a RAM program is a separate obligation; this definition is not an opcode. -/
def repetitions (n : ℕ) : ℕ :=
  ⌈(n : ℝ) * (Real.log (n + 2) / Real.log 2)⌉₊

/-- Exact natural-number description: no real logarithm oracle is needed to
compute the counter. This does not give the RAM cost of computing it. -/
theorem repetitions_eq_clog (n : ℕ) : repetitions n = Nat.clog 2 ((n + 2) ^ n) := by
  rw [← Real.natCeil_logb_natCast]
  unfold repetitions
  congr 1
  simp only [Real.logb, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Real.log_pow]
  ring

theorem repetitions_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ repetitions n := by
  apply Nat.one_le_ceil_iff.mpr
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact mul_pos hnpos (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2)))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

theorem repetitions_le (n : ℕ) : repetitions n ≤ 2 * (n + 2) ^ 2 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hloghalf : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    rw [hloghalf] at h
    linarith
  have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)
  apply Nat.ceil_le.mpr
  have hdiv : Real.log ((n : ℝ) + 2) / Real.log 2 ≤ 2 * ((n : ℝ) + 1) := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    nlinarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg n)]

end LinftySVP.Amplification

/-! ## Charged initialization of the exact repetition counter -/

namespace LinftySVP.Amplification.RepetitionCount

open Algorithm Algorithm.Structured Implementation

end LinftySVP.Amplification.RepetitionCount

namespace LinftySVP.Amplification.Runtime

open Algorithm Algorithm.Structured

end LinftySVP.Amplification.Runtime
