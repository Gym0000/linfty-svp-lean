import LinftySVP.Literature.BoxPeriodization

/-!
# Lemma 4.1 from the explicit L6 analytical input

The sinc normalisation, removal of zero frequency, finiteness of Θ and the
primal tent identity are proved here from the standard analytical fields.
There is no finite-grid or packing hypothesis in these statements.
-/

noncomputable section

namespace LinftySVP.Analysis

open MeasureTheory

variable {n : ℕ}

/-- The periodisation is the actual finite lattice-point count, not a fallback `tsum`. -/
theorem boxPeriodization_eq_ncard (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R)
    (t : Fin n → ℝ) :
    boxPeriodization B R t =
      ({w : lattice B | t + realEmbedding w.1 ∈ realMidpointBox R}.ncard : ℝ) := by
  classical
  have hs := L6.finite_support B hB R hR t
  rw [Set.ncard_eq_toFinset_card _ hs, boxPeriodization,
    tsum_eq_sum (s := hs.toFinset)]
  · calc
      _ = ∑ _w ∈ hs.toFinset, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro w hw
        have hw' : t + realEmbedding w.1 ∈ realMidpointBox R :=
          (hs.mem_toFinset).mp hw
        simp [hw']
      _ = _ := by simp
  · intro w hw
    have hw' : t + realEmbedding w.1 ∉ realMidpointBox R := by
      simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hw
    simp [hw']

theorem summable_thetaTerm (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    Summable (thetaTerm B R) := by
  apply Summable.of_nonneg_of_le (thetaTerm_nonneg B R) _
    (L6.frequency_summable B hB R hR)
  intro ξ
  unfold thetaTerm
  split_ifs
  · exact sincWeight_nonneg _ _
  · exact le_rfl

/-- The zero Fourier coefficient contributes exactly one after normalization. -/
theorem full_sinc_sum_eq_one_add_theta (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    (∑' ξ : lattice (dualBasis B), sincWeight R (realEmbedding ξ.1)) = 1 + theta B R := by
  classical
  rw [(L6.frequency_summable B hB R hR).tsum_eq_add_tsum_ite (zeroFrequency B)]
  rw [show sincWeight R (realEmbedding (zeroFrequency B).1) = 1 by
    simp [zeroFrequency]]
  congr 1
  apply tsum_congr
  intro ξ
  by_cases hξ : ξ.1 = 0
  · have hz : ξ = zeroFrequency B := Subtype.ext hξ
    simp [thetaTerm, hz, zeroFrequency]
  · have hz : ξ ≠ zeroFrequency B := fun h => hξ (congrArg Subtype.val h)
    simp [thetaTerm, hξ, hz]

/-- Extended-real Θ is finite and is exactly the coercion of the convergent real sum. -/
theorem thetaENNReal_eq_ofReal (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    thetaENNReal B R = ENNReal.ofReal (theta B R) := by
  exact (ENNReal.ofReal_tsum_of_nonneg (thetaTerm_nonneg B R)
    (summable_thetaTerm L6 B hB R hR)).symm

theorem thetaENNReal_ne_top (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    thetaENNReal B R ≠ ⊤ := by
  rw [thetaENNReal_eq_ofReal L6 B hB R hR]
  exact ENNReal.ofReal_ne_top

theorem thetaENNReal_toReal (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    (thetaENNReal B R).toReal = theta B R := by
  rw [thetaENNReal_eq_ofReal L6 B hB R hR,
    ENNReal.toReal_ofReal (theta_nonneg B R)]

/-- Lemma 4.1's second moment, with the actual nonzero dual series. -/
theorem boxPeriodization_second_moment (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    (∫ t, boxPeriodization B R t ^ 2 ∂boxFundamentalMeasure B hB) =
      (1 + theta B R) * (R ^ n / covolume B) ^ 2 := by
  rw [L6.parseval B hB R hR, full_sinc_sum_eq_one_add_theta L6 B hB R hR]
  exact mul_comm _ _

theorem boxVariance_eq_second_sub_mean_sq (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    boxVariance B hB R =
      (∫ t, boxPeriodization B R t ^ 2 ∂boxFundamentalMeasure B hB) - boxMean B R ^ 2 := by
  have hi := L6.integrable B hB R hR
  have hs := L6.square_integrable B hB R hR
  have hc : Integrable (fun _ : Fin n → ℝ => boxMean B R ^ 2)
      (boxFundamentalMeasure B hB) := integrable_const _
  unfold boxVariance
  have hexpand : (fun t => (boxPeriodization B R t - boxMean B R) ^ 2) =
      (fun t => boxPeriodization B R t ^ 2 -
        (2 * boxMean B R) * boxPeriodization B R t + boxMean B R ^ 2) := by
    funext t
    ring
  rw [hexpand]
  calc
    _ = (∫ t, boxPeriodization B R t ^ 2 -
        (2 * boxMean B R) * boxPeriodization B R t ∂boxFundamentalMeasure B hB) +
          boxMean B R ^ 2 := by
      simpa [Pi.sub_apply, integral_const] using
        integral_add (hs.sub (hi.const_mul (2 * boxMean B R))) hc
    _ = _ := by
      rw [integral_sub hs (hi.const_mul (2 * boxMean B R)), integral_const_mul, L6.mean B hB R hR]
      ring

/-- Lemma 4.1's relative variance identity. The denominator is strictly positive. -/
theorem boxPeriodization_variance (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    boxVariance B hB R / (R ^ n / covolume B) ^ 2 = theta B R := by
  have hm : boxMean B R ≠ 0 := (boxMean_pos B hB hR).ne'
  rw [boxVariance_eq_second_sub_mean_sq L6 B hB R hR,
    boxPeriodization_second_moment L6 B hB R hR]
  change ((1 + theta B R) * boxMean B R ^ 2 - boxMean B R ^ 2) /
    boxMean B R ^ 2 = _
  field_simp
  ring

/-- The autocorrelation identity with summability, in the primal rational lattice view. -/
theorem latticeTentMass_eq_second_moment (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    latticeTentMass B R =
      covolume B * ∫ t, boxPeriodization B R t ^ 2 ∂boxFundamentalMeasure B hB :=
  (L6.autocorrelation B hB R hR).tsum_eq

/-- The primal tent / dual sinc identity of Lemma 4.1, with full side length `R`. -/
theorem theta_tent_identity (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    1 + theta B R = covolume B / R ^ (2 * n) * latticeTentMass B R := by
  have hD : covolume B ≠ 0 := (covolume_pos hB).ne'
  rw [latticeTentMass_eq_second_moment L6 B hB R hR,
    boxPeriodization_second_moment L6 B hB R hR]
  rw [show R ^ (2 * n) = (R ^ n) ^ 2 by ring_nf]
  field_simp

/-- A useful rearrangement for finite-grid moments, without a division by `R^(2n)`. -/
theorem latticeTentMass_eq_theta (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    latticeTentMass B R = (1 + theta B R) * R ^ (2 * n) / covolume B := by
  rw [latticeTentMass_eq_second_moment L6 B hB R hR,
    boxPeriodization_second_moment L6 B hB R hR]
  rw [show R ^ (2 * n) = (R ^ n) ^ 2 by ring_nf]
  field_simp

end LinftySVP.Analysis
