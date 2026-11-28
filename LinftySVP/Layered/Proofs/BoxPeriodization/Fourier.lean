import LinftySVP.Layered.Proofs.BoxPeriodization.Coordinates
import LinftySVP.Layered.Proofs.BoxPeriodization.Transform
import LinftySVP.Layered.Proofs.Banaszczyk.Gaussian

/-! # Box coefficients on the actual dual lattice -/

noncomputable section

namespace LinftySVP.Layered.Proofs.BoxPeriodization

open MeasureTheory Analysis
open scoped RealInnerProductSpace
variable {n : ℕ}

/-- The integer character of the coefficient torus, evaluated in physical space. -/
def latticeCharacter (B : RationalBasis n) (hB : B.det ≠ 0) (k : Fin n → ℤ) (y : Fin n → ℝ) : ℂ :=
  UnitAddTorus.mFourier (-k) (project B hB y)

theorem character_eq_prod (B : RationalBasis n) (hB : B.det ≠ 0) (k : Fin n → ℤ) (y : Fin n → ℝ) :
    latticeCharacter B hB k y = ∏ i, planeFactor (dualCoordinate B k i) (y i) := by
  obtain ⟨x, rfl⟩ := (basisChange B hB).surjective y
  have hp : project B hB (basisChange B hB x) = Banaszczyk.torusPoint x :=
    congrArg Banaszczyk.torusPoint ((basisChange B hB).symm_apply_apply x)
  have hd : ⟪Banaszczyk.physical B x, Banaszczyk.physical (dualBasis B) (fun i => (k i : ℝ))⟫ =
      ∑ i, dualCoordinate B k i * basisChange B hB x i := by
    rw [dualCoordinate_eq, basisChange_apply]
    rfl
  rw [latticeCharacter, hp, Banaszczyk.character_dual B hB, hd]
  simp only [planeFactor, ← Complex.exp_sum, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]

def torusCount (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ)
    (u : UnitAddTorus (Fin n)) : ℂ := (boxPeriodization B R (physicalRepresentative B hB u) : ℝ)

theorem torusCount_memLp (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) :
    MemLp (torusCount B hB R) 2 (torusHaar n) := by
  obtain ⟨C, hC⟩ := periodization_bounded B hB R
  have hm : Measurable (torusCount B hB R) := Complex.continuous_ofReal.measurable.comp
    ((measurable_periodization B R).comp (measurable_representative B hB))
  refine .of_bound hm.aestronglyMeasurable C (.of_forall fun u => ?_)
  simpa only [torusCount, Complex.norm_real] using hC (physicalRepresentative B hB u)

theorem coefficient (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (torusCount B hB R) k =
      (boxMean B R * ∏ i, normalizedSinc (R * dualCoordinate B k i) : ℝ) := by
  classical
  let c := latticeCharacter B hB k
  let g := (realMidpointBox R).indicator c
  have hc : Continuous c := (UnitAddTorus.mFourier (-k)).continuous.comp (continuous_project B hB)
  have hi : IntegrableOn c (realMidpointBox R) :=
    Measure.integrableOn_of_bounded (bounded_box R).measure_lt_top.ne hc.aestronglyMeasurable
      (.of_forall fun y => ((UnitAddTorus.mFourier (-k)).norm_coe_le_norm
        (project B hB y)).trans_eq UnitAddTorus.mFourier_norm)
  have hfold (t : Fin n → ℝ) :
      (∑' w : realLattice B, g (w.val + t)) = c t * (boxPeriodization B R t : ℂ) := by
    have he (w : realLattice B) : g (w.val + t) = c t * (chi R (w.val + t) : ℂ) := by
      by_cases h : w.val + t ∈ realMidpointBox R <;>
        simp [g, chi, h, c, latticeCharacter, project_add_lattice]
    simp_rw [he, tsum_mul_left, ← Complex.ofReal_tsum, ← periodization_eq]
  calc
    _ = ∫ y, c y * (boxPeriodization B R y : ℂ) ∂boxFundamentalMeasure B hB := by
      refine Eq.trans ?_ (torus_integral B hB (fun y => c y * (boxPeriodization B R y : ℂ)))
      unfold UnitAddTorus.mFourierCoeff
      apply integral_congr_ae
      exact .of_forall fun u => by simp only [c, latticeCharacter, project_representative,
        torusCount, smul_eq_mul]
    _ = (covolume B)⁻¹ • ∫ y, g y := by
      rw [boxFundamentalMeasure, integral_smul_measure, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (covolume_nonneg B)]
      simp_rw [← hfold]
      rw [unfold_integral B hB (hi.integrable_indicator (measurableSet_box R))]
    _ = _ := by
      have hcprod : c = fun y => ∏ i, planeFactor (dualCoordinate B k i) (y i) :=
        funext (character_eq_prod B hB k)
      rw [show (∫ y, g y) = ∫ y in realMidpointBox R, c y from integral_indicator (measurableSet_box R),
        hcprod, integral_box_character R hR, Complex.real_smul]
      simp [boxMean, div_eq_inv_mul, mul_assoc]

end LinftySVP.Layered.Proofs.BoxPeriodization
