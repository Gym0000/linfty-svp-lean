import LinftySVP.Amplification
import LinftySVP.Literature.BoxPeriodization
import LinftySVP.Literature.GeometryOfNumbers
import LinftySVP.Literature.LLL
import FastersvpLean.GDD26.Problem
import FastersvpLean.GDD26.A4MathBounds
import LinftySVP.Literature.Primes
import LinftySVP.Algorithm.Specification
import FastersvpLean.GDD26.A4MathCompletion
import LinftySVP.Lattice.Shortest
import LinftySVP.Algorithm.SpaceFromTime

/-!
# Independent composition lemmas for the eventual main theorem

This module does not assert Theorem 1.1. It supplies the common-probability-space
failure calculation and the uniform-threshold argument. Connecting the six
events to the actual capped basic run, providing their uniform error bounds,
and constructing the dimension dispatcher remain implementation obligations.
-/

noncomputable section

open scoped ENNReal BigOperators Classical
open Filter MeasureTheory

namespace LinftySVP.Main

/-- All six losses must refer to the same actual execution/transcript law. -/
inductive FailureSource
  | prime
  | superlattice
  | midpoint
  | extraction
  | resource
  | finiteRandom
  deriving DecidableEq

instance : Fintype FailureSource where
  elems := {.prime, .superlattice, .midpoint, .extraction, .resource, .finiteRandom}
  complete i := by cases i <;> simp

@[simp] theorem card_failureSource : Fintype.card FailureSource = 6 := by decide

/-- No independence of the six events is assumed. The containment is required
only on the support of the very same law used in every probability bound. -/
theorem failure_union_le {α : Type*} (p : PMF α) (Good : Set α)
    (bad : FailureSource → Set α) (error : FailureSource → ℝ≥0∞)
    (hcover : ∀ a ∈ p.support, a ∉ Good → ∃ i, a ∈ bad i)
    (herror : ∀ i, p.toOuterMeasure (bad i) ≤ error i) :
    p.toOuterMeasure Goodᶜ ≤ ∑ i, error i := by
  calc
    _ ≤ p.toOuterMeasure (⋃ i, bad i) := p.toOuterMeasure_mono (by
      rintro a ⟨ha, hs⟩
      obtain ⟨i, hi⟩ := hcover a hs ha
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
    _ ≤ ∑ i, p.toOuterMeasure (bad i) :=
      measure_iUnion_fintype_le p.toOuterMeasure bad
    _ ≤ _ := Finset.sum_le_sum fun i _ => herror i

/-- Convert the aggregate failure bound to the required success probability. -/
theorem success_two_thirds {α : Type*} (p : PMF α) (Good : Set α)
    (hfail : p.toOuterMeasure Goodᶜ ≤ (1 / 3 : ℝ≥0∞)) :
    (2 / 3 : ℝ≥0∞) ≤ p.toOuterMeasure Good := by
  have hsum := Amplification.probability_add_compl p Good
  have hle : (1 : ℝ≥0∞) ≤ p.toOuterMeasure Good + 1 / 3 := by
    calc
      _ = p.toOuterMeasure Good + p.toOuterMeasure Goodᶜ := hsum.symm
      _ ≤ _ := add_le_add le_rfl hfail
  have h : (1 : ℝ≥0∞) - 1 / 3 ≤ p.toOuterMeasure Good :=
    tsub_le_iff_right.mpr hle
  have he : (2 / 3 : ℝ≥0∞) = 1 - 1 / 3 :=
    ENNReal.eq_sub_of_add_eq' (by simp) Amplification.two_thirds_add_one_third
  rw [he]
  exact h

theorem basic_run_success_of_six_errors {α : Type*} (p : PMF α) (Good : Set α)
    (bad : FailureSource → Set α)
    (hcover : ∀ a ∈ p.support, a ∉ Good → ∃ i, a ∈ bad i)
    (herror : ∀ i, p.toOuterMeasure (bad i) ≤ (1 / 18 : ℝ≥0∞)) :
    (2 / 3 : ℝ≥0∞) ≤ p.toOuterMeasure Good := by
  apply success_two_thirds
  have h := failure_union_le p Good bad (fun _ => (1 / 18 : ℝ≥0∞)) hcover herror
  have he : (6 : ℝ≥0∞) * 18⁻¹ = 1 / 3 := by
    calc
      _ = (ENNReal.ofReal (6 * (18 : ℝ)⁻¹)) := by
        rw [ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      _ = ENNReal.ofReal (1 / 3 : ℝ) := by norm_num
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hsum : (∑ _i : FailureSource, (1 / 18 : ℝ≥0∞)) = 1 / 3 := by
    simpa using he
  exact h.trans_eq hsum

end LinftySVP.Main
