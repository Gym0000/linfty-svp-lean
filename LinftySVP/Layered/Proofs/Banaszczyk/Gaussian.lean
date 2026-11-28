import LinftySVP.Literature.GeometryOfNumbers
import LinftySVP.Layered.Proofs.Banaszczyk.Cells
import FastersvpLean.GDD26.A4MathGS
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Gaussian Poisson summation for the rational column lattice

Banaszczyk (1993), Lemma (1.1)(i), with no modulation and Gaussian width
`s`. We use coefficient coordinates on the unit torus. In physical coordinates
the frequency of `k` is `B⁻ᵀ k` and Lebesgue measure acquires the factor
`1 / |det B|`. Only real Gaussian coefficients enter the tail argument.
-/

noncomputable section

namespace LinftySVP.Layered.Proofs.Banaszczyk

open scoped BigOperators RealInnerProductSpace FourierTransform
open MeasureTheory

variable {n : ℕ}

/-- Physical Euclidean point with real coefficient vector `x`. -/
def physical (B : RationalBasis n) (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((realBasis B).mulVec x)

/-- Distance to the origin in the coset with coefficient shift `x`. -/
def radius (B : RationalBasis n) (x : Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  ‖physical B (fun i => (z i : ℝ) + x i)‖

/-- Ban93 (1.1), scaled Gaussian at distance `r`. -/
def weight (s r : ℝ) : ℝ := Real.exp (-Real.pi * (r / s) ^ 2)

def term (B : RationalBasis n) (s : ℝ) (x : Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  weight s (radius B x z)

def mass (B : RationalBasis n) (s : ℝ) (x : Fin n → ℝ) : ℝ := ∑' z, term B s x z

/-- Coefficient-coordinate projection to the unit torus. -/
def torusPoint (x : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i => (x i : UnitAddCircle)

/-- Real part of the Fourier character at the requested coefficient shift. -/
def phase (x : Fin n → ℝ) (k : Fin n → ℤ) : ℝ :=
  (UnitAddTorus.mFourier k (torusPoint x)).re

/-- A concrete representative in the half-open coefficient cube. -/
def periodized (B : RationalBasis n) (s : ℝ) (u : UnitAddTorus (Fin n)) : ℂ :=
  (mass B s (fun i => (AddCircle.equivIco 1 0 (u i)).1) : ℝ)

/-- Ban93 (1.1), identification of the unshifted physical norm with the project's norm. -/
theorem radius_zero_shift (B : RationalBasis n) (z : Fin n → ℤ) :
    radius B 0 z = FasterSVP.GDD26.norm (latticeMap B z) := by
  unfold radius physical
  simp only [Pi.zero_apply, add_zero, ← realEmbedding_latticeMap]
  exact FasterSVP.GDD26.A4Math.norm_toE _

/-- Ban93 (1.1), the zero-frequency Gaussian weight. -/
@[simp] theorem term_origin (B : RationalBasis n) (s : ℝ) : term B s 0 0 = 1 := by
  simp [term, radius, physical, weight, show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl]

/-- Ban93 (1.1), centered Gaussian convergence by power summability on the Euclidean lattice. -/
theorem summable_centered_exp (B : RationalBasis n) (hB : B.det ≠ 0) {a : ℝ} (ha : a < 0) :
    Summable (fun z => Real.exp (a * (radius B 0 z) ^ 2)) := by
  let : Fact (B.det ≠ 0) := ⟨hB⟩
  let L := euclideanLattice B
  let f (z : Fin n → ℤ) : L := ⟨euclideanEmbedding (latticeMap B z), ⟨_, ⟨z, rfl⟩, rfl⟩⟩
  have hi : Function.Injective f := by
    intro z w h
    apply latticeMap_injective hB
    exact realEmbedding_injective (congrArg (fun v : L => WithLp.ofLp v.val) h)
  have hf (z) : ‖f z‖ = radius B 0 z := by
    rw [radius_zero_shift]
    exact FasterSVP.GDD26.A4Math.norm_toE _
  let r : ℝ := -(Module.finrank ℤ L : ℝ) - 1
  let : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology (euclideanLattice B))
  have hclosed : IsClosed (L : Set (EuclideanSpace ℝ (Fin n))) := L.toAddSubgroup.isClosed_of_discreteTopology
  have ht : Filter.Tendsto (fun u : L => ‖u‖) Filter.cofinite Filter.atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding (e := fun u : L => u.val)
      hclosed.isClosedEmbedding_subtypeVal
  have hsum : Summable (fun u : L => Real.exp (a * ‖u‖ ^ 2)) := by
    apply summable_of_isBigO (ZLattice.summable_norm_rpow L r (by dsimp [r]; linarith))
    simpa [Function.comp_def] using (rexp_neg_quadratic_isLittleO_rpow_atTop ha 0 r).isBigO.comp_tendsto ht
  simpa only [Function.comp_def, hf] using hsum.comp_injective hi

/-- Ban93 (1.1), a compact majorant, needed also to integrate on the unit cube. -/
theorem compact_majorant (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) :
    ∃ M : (Fin n → ℤ) → ℝ, Summable M ∧ ∀ z, ∀ x ∈ K, term B s x z ≤ M z := by
  have hc : Continuous (physical B) := by unfold physical Matrix.mulVec dotProduct; fun_prop
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let a := Real.pi / s ^ 2
  have ha : 0 < a := div_pos Real.pi_pos (sq_pos_of_pos hs)
  refine ⟨fun z => Real.exp (a * R ^ 2) * Real.exp ((-a / 2) * (radius B 0 z) ^ 2),
    (summable_centered_exp B hB (show -a / 2 < 0 by linarith)).mul_left _, ?_⟩
  intro z x hx
  let v := physical B (fun i => (z i : ℝ))
  have hv : radius B 0 z = ‖v‖ := by simp only [radius, Pi.zero_apply, add_zero, v]
  have hxv : radius B x z = ‖v + physical B x‖ := by
    change ‖WithLp.toLp 2 ((realBasis B).mulVec ((fun i => (z i : ℝ)) + x))‖ = _
    rw [Matrix.mulVec_add, WithLp.toLp_add]; rfl
  have ht : ‖v‖ ≤ ‖v + physical B x‖ + R := by
    calc
      ‖v‖ = ‖v + physical B x - physical B x‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖v + physical B x‖ + ‖physical B x‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl (hR x hx)
  have hsq := pow_le_pow_left₀ (norm_nonneg v) ht 2
  have hbound : ‖v‖ ^ 2 ≤ 2 * ‖v + physical B x‖ ^ 2 + 2 * R ^ 2 := by
    nlinarith [sq_nonneg (‖v + physical B x‖ - R)]
  dsimp only
  rw [term, weight, ← Real.exp_add, hxv, hv]
  apply Real.exp_le_exp.mpr
  rw [show -Real.pi * (‖v + physical B x‖ / s) ^ 2 = -a * ‖v + physical B x‖ ^ 2 by dsimp [a]; ring]
  linarith only [mul_le_mul_of_nonneg_left hbound ha.le]

/-- Ban93 (1.1), absolute convergence at each shift. -/
theorem summable_term (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (x : Fin n → ℝ) : Summable (term B s x) := by
  obtain ⟨M, hM, hbound⟩ := compact_majorant B hB hs {x} isCompact_singleton
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun z => hbound z x rfl) hM

/-- Ban93 (1.2), the Fourier character lies in the real unit interval in absolute value. -/
theorem abs_phase_le_one (x : Fin n → ℝ) (k : Fin n → ℤ) : |phase x k| ≤ 1 := by
  exact (Complex.abs_re_le_norm _).trans
    (((UnitAddTorus.mFourier k).norm_coe_le_norm _).trans_eq UnitAddTorus.mFourier_norm)

/-- Ban93 (1.2), character at the zero frequency. -/
@[simp] theorem phase_zero_frequency (x : Fin n → ℝ) : phase x 0 = 1 := by
  simp [phase, UnitAddTorus.mFourier_zero]

/-- Ban93 (1.2), every character at the zero shift. -/
@[simp] theorem phase_zero_shift (k : Fin n → ℤ) : phase 0 k = 1 := by
  simp [phase, torusPoint, UnitAddTorus.mFourier]

/-- Ban93 (1.1), changing the integer lift of a coefficient shift reindexes the sum. -/
theorem mass_add_int (B : RationalBasis n) (s : ℝ) (x : Fin n → ℝ) (v : Fin n → ℤ) :
    mass B s (fun i => x i + (v i : ℝ)) = mass B s x := by
  calc
    _ = ∑' z, term B s x (Equiv.addRight v z) := by
      unfold mass
      apply tsum_congr
      intro z
      simp [term, radius, Equiv.coe_addRight, add_assoc, add_comm (x _) (_ : ℝ)]
    _ = _ := (Equiv.addRight v).tsum_eq _

/-- Ban93 (1.1), evaluating the torus sum at any lift, including faces of the cell. -/
theorem periodized_at (B : RationalBasis n) (s : ℝ) (x : Fin n → ℝ) :
    periodized B s (torusPoint x) = (mass B s x : ℂ) := by
  have hrep (i) : (AddCircle.equivIco 1 0 (torusPoint x i)).1 = x i + ((-⌊x i⌋ : ℤ) : ℝ) := by
    change (AddCircle.equivIco 1 0 (QuotientAddGroup.mk (x i))).1 = _
    simp [AddCircle.coe_equivIco_mk_apply, Int.fract, sub_eq_add_neg]
  unfold periodized
  rw [funext hrep, mass_add_int B s x (fun i => -⌊x i⌋)]

/-- Ban93 (1.1), the integer translates define a continuous torus function. -/
theorem continuous_periodized (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s) :
    Continuous (periodized B s) := by
  have hproj : IsOpenQuotientMap (torusPoint (n := n)) :=
    IsOpenQuotientMap.piMap (fun _ : Fin n =>
      (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle)))
  apply hproj.continuous_comp_iff.mp
  change Continuous (fun x => periodized B s (torusPoint x))
  simp_rw [periodized_at]
  apply Complex.continuous_ofReal.comp
  apply continuous_iff_continuousAt.mpr
  intro x
  let K := Metric.closedBall x 1
  obtain ⟨M, hM, hb⟩ := compact_majorant B hB hs K (isCompact_closedBall x 1)
  have ht (z : Fin n → ℤ) : Continuous (fun y => term B s y z) := by
    unfold term weight radius physical Matrix.mulVec dotProduct
    fun_prop
  have hc : ContinuousOn (mass B s) K := continuousOn_tsum (fun z => (ht z).continuousOn) hM
    (fun z y hy => by simpa only [Real.norm_eq_abs, abs_of_pos (show 0 < term B s y z from
      Real.exp_pos _)] using hb z y hy)
  exact (hc x (Metric.mem_closedBall_self zero_le_one)).continuousAt (Metric.closedBall_mem_nhds _ zero_lt_one)

/-- Integrand for the torus coefficient after unfolding. -/
def coefficientDensity (B : RationalBasis n) (s : ℝ) (k : Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  UnitAddTorus.mFourier (-k) (torusPoint x) *
    (weight s ‖physical B x‖ : ℂ)

/-- The coefficient integral before the change of basis. -/
def coefficientIntegral (B : RationalBasis n) (s : ℝ) (k : Fin n → ℤ) : ℂ :=
  ∫ x, coefficientDensity B s k x

/-- Ban93 (1.1)(i), pushforward of Lebesgue measure under the normalized column matrix. -/
theorem scaled_physical_volume (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s) :
    Measure.map (fun x => s⁻¹ • physical B x) volume =
      ENNReal.ofReal (s ^ n / covolume B) • volume := by
  let A := s⁻¹ • realBasis B
  have hdet : A.det = s⁻¹ ^ n * (B.det : ℝ) := by simp [A]
  have hA : A.det ≠ 0 := by rw [hdet]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs.ne')) (by exact_mod_cast hB)
  have hc : (fun x => s⁻¹ • physical B x) = WithLp.toLp 2 ∘ Matrix.toLin' A := by
    funext x
    simp [Matrix.toLin'_apply, A, physical]
  rw [hc, ← Measure.map_map (PiLp.volume_preserving_toLp (Fin n)).measurable
    (LinearMap.continuous_on_pi _).measurable, Real.map_matrix_volume_pi_eq_smul_volume_pi hA,
    Measure.map_smul, (PiLp.volume_preserving_toLp (Fin n)).map_eq]
  all_goals try exact (PiLp.volume_preserving_toLp (Fin n)).aemeasurable
  simp [hdet, covolume, abs_mul, abs_inv, abs_pow, abs_of_pos hs, div_eq_mul_inv, mul_comm]

/-- Ban93 (1.1)(i), absolute integrability of the translated-character coefficient integral. -/
theorem integrable_coefficientDensity (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (k : Fin n → ℤ) : Integrable (coefficientDensity B s k) := by
  let g (y : EuclideanSpace ℝ (Fin n)) := (weight 1 ‖y‖ : ℂ)
  have hg : Integrable g := by
    simpa [g, weight] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 (0 : EuclideanSpace ℝ (Fin n))
  have hp : Continuous (fun x => s⁻¹ • physical B x) := by unfold physical Matrix.mulVec dotProduct; fun_prop
  have hmap : Integrable g (Measure.map (fun x => s⁻¹ • physical B x) volume) := by
    rw [scaled_physical_volume B hB hs]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hw : Integrable (fun x => (weight s ‖physical B x‖ : ℂ)) := by
    simpa [Function.comp_def, g, weight, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      div_eq_mul_inv, mul_comm] using hmap.comp_measurable hp.measurable
  have htor : Continuous (torusPoint (n := n)) :=
    continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i)
  exact hw.bdd_mul ((UnitAddTorus.mFourier (-k)).continuous.comp htor).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x =>
      ((UnitAddTorus.mFourier (-k)).norm_coe_le_norm (torusPoint x)).trans_eq UnitAddTorus.mFourier_norm)

/-- Ban93 (1.1)(i), unfolding one normalized torus cell over all its integer translates. -/
theorem coefficient_unfold (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (periodized B s) k = coefficientIntegral B s k := by
  have hterm (x : Fin n → ℝ) (z : Fin n → ℤ) :
      coefficientDensity B s k ((fun i => (z i : ℝ)) + x) =
        UnitAddTorus.mFourier (-k) (torusPoint x) * (term B s x z : ℂ) := by
    have ht : torusPoint ((fun i => (z i : ℝ)) + x) = torusPoint x := by
      funext i
      have hz : ((z i : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨z i, by simp⟩
      simp only [torusPoint, Pi.add_apply, AddCircle.coe_add, hz, zero_add]
    unfold coefficientDensity
    rw [ht]
    rfl
  have he (x) : UnitAddTorus.mFourier (-k) (torusPoint x) • periodized B s (torusPoint x) =
      ∑' z : Fin n → ℤ, coefficientDensity B s k ((fun i => (z i : ℝ)) + x) := by
    simp_rw [hterm, periodized_at, smul_eq_mul, tsum_mul_left, mass, Complex.ofReal_tsum]
  calc
    _ = ∫ x in cell (0 : Fin n → ℤ), UnitAddTorus.mFourier (-k) (torusPoint x) •
          periodized B s (torusPoint x) := by
      unfold torusPoint
      simpa only [cell, Pi.zero_apply, Int.cast_zero, zero_add] using
        UnitAddTorus.mFourierCoeff_eq_integral (periodized B s) k (0 : Fin n → ℝ)
    _ = _ := by
      simp_rw [he]
      exact integral_cell_tsum (integrable_coefficientDensity B hB hs k)

/-- Ban93 (1.1)(i), the dual character pairing in arbitrary real coefficient coordinates. -/
theorem character_dual (B : RationalBasis n) (hB : B.det ≠ 0) (x : Fin n → ℝ) (k : Fin n → ℤ) :
    UnitAddTorus.mFourier (-k) (torusPoint x) =
      Complex.exp (((-2 * Real.pi * ⟪physical B x,
        physical (Analysis.dualBasis B) (fun i => (k i : ℝ))⟫ : ℝ) : ℂ) * Complex.I) := by
  let D := Analysis.dualBasis B
  let v : Fin n → ℝ := fun i => (k i : ℝ)
  have hm : (realBasis B).transpose * realBasis D = 1 := by
    have he := congrArg (algebraMap ℚ ℝ).mapMatrix (Analysis.transpose_mul_dualBasis B hB)
    simpa only [map_mul, map_one, RingHom.mapMatrix_apply, Matrix.transpose_map, realBasis, D] using he
  have hd : (realBasis B).transpose.mulVec ((realBasis D).mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
  have hinner : ⟪physical B x, physical D v⟫ = dotProduct x v := by
    change (∑ i, (realBasis D).mulVec v i * (realBasis B).mulVec x i) = _
    exact (Matrix.dotProduct_transpose_mulVec (realBasis B) x ((realBasis D).mulVec v)).symm.trans
      (congrArg (dotProduct x) hd)
  change _ = Complex.exp (((-2 * Real.pi * ⟪physical B x, physical D v⟫ : ℝ) : ℂ) * Complex.I)
  rw [hinner]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusPoint, fourier_coe_apply, Pi.neg_apply,
    Int.cast_neg, Complex.ofReal_one, div_one, ← Complex.exp_sum]
  congr 1
  simp only [dotProduct, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul, v, Complex.ofReal_intCast]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Ban93 (1.1)(i), the self-dual Gaussian on Euclidean space, at unit width. -/
theorem unit_gaussian_integral (w : EuclideanSpace ℝ (Fin n)) :
    (∫ y : EuclideanSpace ℝ (Fin n),
      Complex.exp (((-2 * Real.pi * ⟪y, w⟫ : ℝ) : ℂ) * Complex.I) *
        (weight 1 ‖y‖ : ℂ)) = (weight 1 ‖w‖ : ℂ) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg := fourier_gaussian_innerProductSpace (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos) w
  rw [Real.fourier_eq', div_self hp, Complex.one_cpow, one_mul] at hg
  rw [show -(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / Real.pi = -Real.pi * (‖w‖ : ℂ) ^ 2 by field_simp] at hg
  simpa only [weight, div_one, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, smul_eq_mul] using hg

/-- Ban93 (1.1)(i), the Jacobian and inverse-transpose frequency for a column basis. -/
theorem coefficient_change_basis (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (k : Fin n → ℤ) :
    coefficientIntegral B s k = (s ^ n / covolume B * term (Analysis.dualBasis B) s⁻¹ 0 k : ℝ) := by
  let v := physical (Analysis.dualBasis B) (fun i => (k i : ℝ))
  let w := s • v
  let f (y : EuclideanSpace ℝ (Fin n)) :=
    Complex.exp (((-2 * Real.pi * ⟪y, w⟫ : ℝ) : ℂ) * Complex.I) * (weight 1 ‖y‖ : ℂ)
  have hf : Continuous f := by unfold f weight; fun_prop
  have hp : Continuous (fun x => s⁻¹ • physical B x) := by unfold physical Matrix.mulVec dotProduct; fun_prop
  have hterm (x) : UnitAddTorus.mFourier (-k) (torusPoint x) * (weight s ‖physical B x‖ : ℂ) =
      f (s⁻¹ • physical B x) := by
    rw [character_dual B hB]
    simp [f, w, v, real_inner_smul_left, real_inner_smul_right, norm_smul, weight,
      Real.norm_eq_abs, abs_of_pos hs, hs.ne', div_eq_mul_inv, mul_comm, mul_left_comm]
  have hw : weight 1 ‖w‖ = term (Analysis.dualBasis B) s⁻¹ 0 k := by
    simp [w, v, term, radius, weight, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_comm]
  unfold coefficientIntegral coefficientDensity
  simp_rw [hterm]
  rw [← integral_map_of_stronglyMeasurable hp.measurable hf.stronglyMeasurable,
    scaled_physical_volume B hB hs, integral_smul_measure, ENNReal.toReal_ofReal
      (div_nonneg (pow_nonneg hs.le _) (covolume_nonneg B))]
  rw [show (∫ y, f y) = (weight 1 ‖w‖ : ℂ) from unit_gaussian_integral w, hw]
  exact (Complex.ofReal_mul _ _).symm

/-- Ban93 (1.1)(i), real Poisson summation, evaluated only in the chosen coefficient cell. -/
theorem gaussian_poisson (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1) :
    mass B s x = (s ^ n / covolume B) *
      ∑' k, term (Analysis.dualBasis B) s⁻¹ 0 k * phase x k := by
  let f : C(UnitAddTorus (Fin n), ℂ) := ⟨periodized B s, continuous_periodized B hB hs⟩
  let c := s ^ n / covolume B
  let a := term (Analysis.dualBasis B) s⁻¹ 0
  have hcoeff (k) : UnitAddTorus.mFourierCoeff f k = ((c * a k : ℝ) : ℂ) :=
    (coefficient_unfold B hB hs k).trans (coefficient_change_basis B hB hs k)
  have ha : Summable a :=
    summable_term _ (Analysis.dualBasis_det_ne_zero hB) (inv_pos.mpr hs) 0
  have hf : Summable (UnitAddTorus.mFourierCoeff f) := by
    simpa only [funext hcoeff, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasSum (ha.mul_left c).hasSum).summable
  have h := Complex.reCLM.hasSum
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hf (torusPoint x))
  have hx' (i) : ((AddCircle.equivIco 1 0 (torusPoint x i)).1) = x i :=
    AddCircle.equivIco_coe_of_mem (by simpa using hx i)
  have heval : (f (torusPoint x)).re = mass B s x := by
    change mass B s _ = _
    rw [funext hx']
  have hsum : HasSum (fun k => c * (a k * phase x k)) (mass B s x) := by
    simpa only [Complex.reCLM_apply, heval, hcoeff, smul_eq_mul, Complex.re_ofReal_mul,
      phase, mul_assoc] using h
  simpa only [tsum_mul_left] using hsum.tsum_eq.symm

end LinftySVP.Layered.Proofs.Banaszczyk
