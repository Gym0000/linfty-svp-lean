import LinftySVP.Algorithm.Specification
import FastersvpLean.GDD26.A4MathCompletion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# L8: weak dyadic prime density

`WeakPrimeDensity` states the following bound with an absolute positive constant
and an absolute threshold: for every `Y` above the threshold, the interval
`[Y, 2*Y]` contains at least `constant * Y / log Y` primes. Natural logarithms
are used throughout this module.

The bound is a weak corollary of classical estimates, for example of Theorem 6.9,
equation (6.5), in Pierre Dusart, *Estimates of some functions over primes
without R.H.*, arXiv:1002.0442v1. This repository proves it from the central
binomial coefficient: `weakPrimeDensity_holds` in
`LinftySVP/Layered/Proofs/WeakPrimeDensity.lean`.

The closed interval convention is `[Y, 2*Y]`, with exactly `Y+1` integer
candidates. A successful random search and its failure probability are separate
theorems, not fields of this structure. Candidates are tested by Miller–Rabin
rounds (`primeTest` in `LinftySVP/Layered/Main/Model.lean`), whose error bound is
`millerRabinError_holds` in `LinftySVP/Layered/Proofs/MillerRabin.lean`.
-/

noncomputable section

namespace LinftySVP.Literature

open FasterSVP.GDD26 LinftySVP.Algorithm

/-- The actual finite set counted by the density input. This is a mathematical
reference set, not a proposal to enumerate a large interval on the machine. -/
def primesInDyadicInterval (Y : ℕ) : Finset ℕ :=
  (Finset.Icc Y (2 * Y)).filter Nat.Prime

@[simp] theorem mem_primesInDyadicInterval {Y p : ℕ} :
    p ∈ primesInDyadicInterval Y ↔ Y ≤ p ∧ p ≤ 2 * Y ∧ Nat.Prime p := by
  simp only [primesInDyadicInterval, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- Weak consequence of the fixed prime-counting bounds. Both the constant and
threshold are absolute: they are fields of one input chosen before `Y`. No
sampling, searching, failure probability, or project-specific parameter is a
field of this structure. -/
structure WeakPrimeDensity where
  constant : ℝ
  constant_pos : 0 < constant
  threshold : ℕ
  threshold_two : 2 ≤ threshold
  card_lower : ∀ Y : ℕ, threshold ≤ Y →
    constant * (Y : ℝ) / Real.log (Y : ℝ) ≤ (primesInDyadicInterval Y).card

/-- The denominator for a closed dyadic interval really is `Y+1`. -/
theorem card_dyadicInterval (Y : ℕ) : (Finset.Icc Y (2 * Y)).card = Y + 1 := by
  rw [Nat.card_Icc]
  omega

/-- The success fraction of one ideal uniform draw from the closed interval.
The probability bridge to a concrete PMF belongs to the search construction. -/
def dyadicPrimeFraction (Y : ℕ) : ℝ :=
  ((primesInDyadicInterval Y).card : ℝ) / (Y + 1 : ℕ)

theorem dyadicPrimeFraction_le_one (Y : ℕ) : dyadicPrimeFraction Y ≤ 1 := by
  have hc : (primesInDyadicInterval Y).card ≤ Y + 1 := by
    simpa only [primesInDyadicInterval, card_dyadicInterval] using
      (Finset.card_filter_le (Finset.Icc Y (2 * Y)) Nat.Prime)
  unfold dyadicPrimeFraction
  apply (div_le_one (by positivity : (0 : ℝ) < (Y + 1 : ℕ))).mpr
  exact_mod_cast hc

/-- The weak density input implies the required inverse-logarithmic fraction.
The factor two pays for using `Y+1` closed-interval candidates. -/
theorem WeakPrimeDensity.oneDraw_lower (density : WeakPrimeDensity)
    {Y : ℕ} (hY : density.threshold ≤ Y) :
    density.constant / (2 * Real.log (Y : ℝ)) ≤ dyadicPrimeFraction Y := by
  have htwo : 2 ≤ Y := density.threshold_two.trans hY
  have hYreal : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hlog : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast htwo)
  unfold dyadicPrimeFraction
  apply (le_div_iff₀ (by positivity)).mpr
  have hdivide : density.constant / (2 * Real.log (Y : ℝ)) * (Y + 1 : ℕ) ≤
      density.constant * (Y : ℝ) / Real.log (Y : ℝ) := by
    calc
      _ ≤ density.constant / (2 * Real.log (Y : ℝ)) * (2 * (Y : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _
          (le_of_lt (div_pos density.constant_pos (mul_pos two_pos hlog)))
        push_cast
        linarith
      _ = _ := by field_simp
  exact hdivide.trans (density.card_lower Y hY)

end LinftySVP.Literature
