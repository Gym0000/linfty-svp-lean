import LinftySVP.Layered.Proofs.BoxPeriodization.Autocorrelation
import LinftySVP.Layered.Proofs.BoxPeriodization.Fourier

/-! # Full-spectrum Parseval for the periodized box -/

noncomputable section

namespace LinftySVP.Layered.Proofs.BoxPeriodization

open MeasureTheory Analysis
variable {n : ℕ}

/-- Index a full-rank rational column lattice by its integer coefficients. -/
def coordinateEquiv (B : RationalBasis n) (hB : B.det ≠ 0) : (Fin n → ℤ) ≃ lattice B :=
  Equiv.ofBijective (fun z => ⟨latticeMap B z, ⟨z, rfl⟩⟩) (by
    constructor
    · intro z w h
      exact latticeMap_injective hB (congrArg Subtype.val h)
    · rintro ⟨v, z, rfl⟩
      exact ⟨z, rfl⟩)

/-- Parseval gives convergence and its exact sum at the same time. -/
theorem spectrum (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    HasSum (fun ξ : lattice (dualBasis B) => sincWeight R (realEmbedding ξ.1))
      ((∫ y, boxPeriodization B R y ^ 2 ∂boxFundamentalMeasure B hB) / boxMean B R ^ 2) := by
  let g := torusCount B hB R
  have hg := torusCount_memLp B hB R
  let f := hg.toLp g
  have hfg : ⇑f =ᵐ[torusHaar n] g := hg.coeFn_toLp
  have hc (k : Fin n → ℤ) : ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 =
      boxMean B R ^ 2 * sincWeight R (dualCoordinate B k) := by
    have he : UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k := by
      apply integral_congr_ae
      filter_upwards [hfg] with u hu
      rw [hu]
    rw [he, coefficient B hB R hR, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    simp only [sincWeight, Finset.prod_pow]
  have hsecond : (∫ u, ‖f u‖ ^ 2 ∂torusHaar n) =
      ∫ y, boxPeriodization B R y ^ 2 ∂boxFundamentalMeasure B hB := by
    refine Eq.trans ?_ (torus_integral B hB (fun y => boxPeriodization B R y ^ 2))
    apply integral_congr_ae
    filter_upwards [hfg] with u hu
    simp only [hu, g, torusCount, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs : HasSum (fun k => boxMean B R ^ 2 * sincWeight R (dualCoordinate B k))
      (∫ y, boxPeriodization B R y ^ 2 ∂boxFundamentalMeasure B hB) := by
    have hp : HasSum (fun k => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2)
        (∫ u, ‖f u‖ ^ 2 ∂torusHaar n) := UnitAddTorus.hasSum_sq_mFourierCoeff f
    simpa only [hc, hsecond] using hp
  apply (coordinateEquiv (dualBasis B) (dualBasis_det_ne_zero hB)).hasSum_iff.mp
  change HasSum (fun k => sincWeight R (dualCoordinate B k)) _
  exact (hs.div_const (boxMean B R ^ 2)).congr_fun fun k =>
    (mul_div_cancel_left₀ (sincWeight R (dualCoordinate B k))
      (pow_ne_zero 2 (boxMean_pos B hB hR).ne')).symm

end LinftySVP.Layered.Proofs.BoxPeriodization

namespace LinftySVP.Layered.Proofs

open Analysis

/-- The seven box-periodization properties for the normalized public basis cell. -/
theorem boxPeriodization_holds : Literature.BoxPeriodization where
  finite_support B hB R _ t := BoxPeriodization.finite_support B hB R t
  integrable B hB R _ := (BoxPeriodization.periodization_memLp B hB R 1 _).integrable le_rfl
  square_integrable B hB R _ := (BoxPeriodization.periodization_memLp B hB R 2 _).integrable_sq
  mean := BoxPeriodization.mean
  frequency_summable B hB R hR := (BoxPeriodization.spectrum B hB R hR).summable
  parseval B hB R hR := by
    rw [(BoxPeriodization.spectrum B hB R hR).tsum_eq]
    exact (mul_div_cancel₀ _ (pow_ne_zero 2 (boxMean_pos B hB hR).ne')).symm
  autocorrelation B hB R _ := BoxPeriodization.autocorrelation B hB R

end LinftySVP.Layered.Proofs
