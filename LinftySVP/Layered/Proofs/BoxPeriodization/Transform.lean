import LinftySVP.Layered.Proofs.BoxPeriodization.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! # Fourier transform of the centered half-open box -/

noncomputable section

namespace LinftySVP.Layered.Proofs.BoxPeriodization

open MeasureTheory Analysis
variable {n : ℕ}

/-- One factor of the physical Fourier character, with the negative exponent. -/
def planeFactor (ξ x : ℝ) : ℂ := Complex.exp (((-2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I)

theorem integral_planeFactor (R : ℝ) (hR : 0 < R) (ξ : ℝ) :
    (∫ x in Set.Ico (-(R / 2)) (R / 2), planeFactor ξ x) = (R * normalizedSinc (R * ξ) : ℝ) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -(R / 2) ≤ R / 2)]
  by_cases hξ : ξ = 0
  · subst ξ
    simp [planeFactor]
  let c := -2 * Real.pi * ξ
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
  change (∫ x in -(R / 2)..R / 2, (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) (c * x)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) hc, mul_neg, integral_exp_mul_I_eq_sinc]
  have hr : c * (R / 2) = -(Real.pi * (R * ξ)) := by dsimp [c]; ring
  rw [hr, Real.sinc_neg, Complex.real_smul, normalizedSinc]
  push_cast
  field_simp [(by exact_mod_cast hc)]
  dsimp [c]
  push_cast
  ring

theorem integral_box_character (R : ℝ) (hR : 0 < R) (ξ : Fin n → ℝ) :
    (∫ x in realMidpointBox R, ∏ i, planeFactor (ξ i) (x i)) =
      (R ^ n * ∏ i, normalizedSinc (R * ξ i) : ℝ) := by
  rw [midpointBox_eq_pi]
  change (∫ x, ∏ i, planeFactor (ξ i) (x i)
    ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
      (Set.univ.pi (fun _ => Set.Ico (-(R / 2)) (R / 2)))) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun i => planeFactor (ξ i))]
  simp only [integral_planeFactor R hR, Complex.ofReal_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow, Complex.ofReal_prod]

end LinftySVP.Layered.Proofs.BoxPeriodization
