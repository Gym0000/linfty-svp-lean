import LinftySVP.Superlattice.Construction
import LinftySVP.Analysis.BoxPeriodization

/-!
# Uniform nonzero-vector kernel averages

All identities first live in `ENNReal`; no summability or Gaussian hypothesis
is hidden in them.  The `pL` term contains all nonzero forced vectors.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

namespace LinftySVP.Superlattice

open scoped BigOperators ENNReal

variable {n p : ℕ} [Fact p.Prime]

/-- The exact survival coefficient; subtractions occur in `ℕ`. -/
def survivalCoefficient (n p : ℕ) : ℝ≥0∞ :=
  (p ^ (n - 1) - 1 : ℕ) / (p ^ n - 1 : ℕ)

/-- Uniform average over the paper's nonzero-vector sample space. -/
def vectorExpectedMass (f : (Fin n → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  (1 / (p ^ n - 1 : ℕ) : ℝ≥0∞) *
    ∑ u ∈ Finset.univ.erase (0 : GFH26a.V n p), GFH26a.mass f (coordinateKernel u)

/-- Exact transport of finite uniform averages, for any ENNReal statistic. -/
theorem sum_nonzero_vectors_eq_functionals (g : GFH26a.Dual n p → ℝ≥0∞) :
    (∑ u ∈ Finset.univ.erase (0 : GFH26a.V n p), g (dotFunctionalEquiv n p u)) =
      ∑ φ ∈ GFH26a.nonzeroFunctionals n p, g φ := by
  apply Finset.sum_bij (fun u _ => dotFunctionalEquiv n p u)
  · intro u hu
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
    simp [GFH26a.nonzeroFunctionals, hu]
  · intro u hu v hv h
    exact (dotFunctionalEquiv n p).injective h
  · intro φ hφ
    refine ⟨(dotFunctionalEquiv n p).symm φ, ?_, by simp⟩
    simp only [GFH26a.nonzeroFunctionals, Finset.mem_erase,
      Finset.mem_univ, and_true] at hφ
    simp [hφ]
  · intro u hu
    rfl

/-- Reuse of `GFH26a.expected_mass`, now for uniformly sampled nonzero vectors. -/
theorem vector_expected_mass (hn : 1 ≤ n) (f : (Fin n → ℤ) → ℝ≥0∞) :
    vectorExpectedMass (p := p) f =
      GFH26a.mass f (GFH26a.pL (p := p)) + survivalCoefficient n p *
        ∑' x : Fin n → ℤ, if x ∉ GFH26a.pL (p := p) then f x else 0 := by
  unfold vectorExpectedMass coordinateKernel
  rw [sum_nonzero_vectors_eq_functionals (fun φ => GFH26a.mass f (GFH26a.M φ))]
  exact GFH26a.expected_mass hn f

/-- Splitting the full nonzero mass avoids subtraction of infinite series. -/
theorem mass_partition (f : (Fin n → ℤ) → ℝ≥0∞) :
    GFH26a.mass f ⊤ = GFH26a.mass f (GFH26a.pL (p := p)) +
      ∑' x : Fin n → ℤ, if x ∉ GFH26a.pL (p := p) then f x else 0 := by
  unfold GFH26a.mass
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro x
  by_cases hx : x = 0
  · subst x
    simp
  · by_cases hp : x ∈ GFH26a.pL (p := p) <;> simp [hx, hp]

theorem survivalCoefficient_lt_inv (hn : 1 ≤ n) :
    survivalCoefficient n p < (p : ℝ≥0∞)⁻¹ := by
  have hp := (Fact.out : p.Prime).two_le
  have he : p ^ n = p ^ (n - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  have hb : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  have hd : 0 < p ^ n - 1 := by
    have ht : 1 < p ^ n := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hi : p * (p ^ (n - 1) - 1) < p ^ n - 1 := by
    have hs : p ^ (n - 1) = (p ^ (n - 1) - 1) + 1 := by omega
    rw [hs, Nat.add_mul, Nat.one_mul] at he
    rw [Nat.mul_comm p]
    omega
  have hc : ((p : ℝ≥0∞) * (p ^ (n - 1) - 1 : ℕ)) < (p ^ n - 1 : ℕ) := by
    exact_mod_cast hi
  unfold survivalCoefficient
  apply (ENNReal.div_lt_iff (Or.inl (by exact_mod_cast (Nat.ne_of_gt hd))) (by simp)).mpr
  rw [mul_comm (p : ℝ≥0∞)⁻¹, ← div_eq_mul_inv]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by
      exact_mod_cast (Nat.ne_zero_of_lt (by omega : 0 < p))))
    (by simp)).mpr (by simpa [mul_comm] using hc)

theorem survivalCoefficient_le_one (hn : 1 ≤ n) : survivalCoefficient n p ≤ 1 := by
  have hp := (Fact.out : p.Prime).two_le
  exact (survivalCoefficient_lt_inv hn).le.trans (by
    apply ENNReal.inv_le_one.mpr
    exact_mod_cast (by omega : 1 ≤ p))

/-- The requested convex-combination identity, valid even for infinite masses. -/
theorem vector_expected_mass_blend (hn : 1 ≤ n) (f : (Fin n → ℤ) → ℝ≥0∞) :
    vectorExpectedMass (p := p) f =
      survivalCoefficient n p * GFH26a.mass f ⊤ +
        (1 - survivalCoefficient n p) * GFH26a.mass f (GFH26a.pL (p := p)) := by
  rw [vector_expected_mass hn, mass_partition (p := p), mul_add]
  have hc := tsub_add_cancel_of_le (survivalCoefficient_le_one (p := p) hn)
  calc
    _ = ((1 - survivalCoefficient n p) + survivalCoefficient n p) *
          GFH26a.mass f (GFH26a.pL (p := p)) +
        survivalCoefficient n p *
          ∑' x : Fin n → ℤ, if x ∉ GFH26a.pL (p := p) then f x else 0 := by rw [hc, one_mul]
    _ = _ := by rw [add_mul]; ac_rfl

/-- Nonzero mass on an actual Euclidean integer submodule. -/
def nonzeroMass (W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (H : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∑' y : H, if (y : EuclideanSpace ℝ (Fin n)) ≠ 0 then W y else 0

/-- Nonzero mass on `p H`, parametrized injectively by `H`. -/
def scaledNonzeroMass (W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (H : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (p : ℕ) : ℝ≥0∞ :=
  ∑' y : H, if (y : EuclideanSpace ℝ (Fin n)) ≠ 0 then W (p • y.1) else 0

theorem coordinate_mass_eq_subgroup_sum (f : (Fin n → ℤ) → ℝ≥0∞)
    (H : AddSubgroup (Fin n → ℤ)) :
    GFH26a.mass f H = ∑' z : H, if (z : Fin n → ℤ) ≠ 0 then f z else 0 := by
  have hs := tsum_subtype (H : Set (Fin n → ℤ)) (fun z => if z ≠ 0 then f z else 0)
  simp only [SetLike.coe_sort_coe] at hs
  rw [hs]
  unfold GFH26a.mass
  apply tsum_congr
  intro z
  by_cases hz : z ∈ H <;> by_cases hnz : z = 0 <;>
    simp [Set.indicator, hz, hnz]

theorem nonzeroMass_dual_eq (B : RationalBasis n) (hB : B.det ≠ 0)
    (W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    nonzeroMass W (GFH26a.EuclideanDual.dual (euclideanLattice B)) =
      GFH26a.mass (fun z => W (dualCoordinateMap B hB z)) ⊤ := by
  unfold nonzeroMass
  rw [← (dualCoordinateEquiv B hB).toEquiv.tsum_eq]
  unfold GFH26a.mass
  apply tsum_congr
  intro z
  have hz : dualCoordinateMap B hB z = 0 ↔ z = 0 :=
    map_eq_zero_iff _ (dualCoordinateMap_injective B hB)
  simp [hz]

theorem nonzeroMass_random_dual_eq (B : RationalBasis n) (hB : B.det ≠ 0)
    (W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (u : Fin n → ℤ) :
    nonzeroMass W (GFH26a.EuclideanDual.dual (euclideanSuperlattice B p u)) =
      GFH26a.mass (fun z => W (dualCoordinateMap B hB z))
        (coordinateKernel (GFH26a.red (p := p) u)) := by
  unfold nonzeroMass
  rw [← (kernelDualEquiv B hB u).toEquiv.tsum_eq, coordinate_mass_eq_subgroup_sum]
  apply tsum_congr
  intro z
  have hz : dualCoordinateMap B hB z.1 = 0 ↔ z.1 = 0 :=
    map_eq_zero_iff _ (dualCoordinateMap_injective B hB)
  simp [hz]

theorem scaledNonzeroMass_dual_eq (B : RationalBasis n) (hB : B.det ≠ 0)
    (W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    scaledNonzeroMass W (GFH26a.EuclideanDual.dual (euclideanLattice B)) p =
      GFH26a.mass (fun z => W (dualCoordinateMap B hB z)) (GFH26a.pL (p := p)) := by
  unfold scaledNonzeroMass
  rw [← (dualCoordinateEquiv B hB).toEquiv.tsum_eq,
    coordinate_mass_eq_subgroup_sum, ← (pCoordinatesEquiv (n := n) (p := p)).toEquiv.tsum_eq]
  apply tsum_congr
  intro z
  have hz : dualCoordinateMap B hB z = 0 ↔ z = 0 :=
    map_eq_zero_iff _ (dualCoordinateMap_injective B hB)
  have hpz : p • z = 0 ↔ z = 0 := by
    constructor
    · intro h
      apply (pCoordinatesEquiv (p := p)).injective
      apply Subtype.ext
      simpa using h
    · rintro rfl
      simp
  change (if dualCoordinateMap B hB z ≠ 0 then W (p • dualCoordinateMap B hB z) else 0) =
    if p • z ≠ 0 then W (dualCoordinateMap B hB (p • z)) else 0
  simp only [map_nsmul, ne_eq, hz, hpz]

/-- Uniform nonzero-vector expectation of the actual superlattice dual mass. -/
def expectedDualMass (B : RationalBasis n)
    (W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  (1 / (p ^ n - 1 : ℕ) : ℝ≥0∞) *
    ∑ u ∈ Finset.univ.erase (0 : GFH26a.V n p),
      nonzeroMass W (GFH26a.EuclideanDual.dual (euclideanSuperlattice B p (sampleLift u)))

/-- The complete arbitrary-weight identity on the concrete Euclidean objects.
Substitute T03's nonnegative sinc-square product for `W`. -/
theorem expected_dual_mass_blend (hn : 1 ≤ n) (B : RationalBasis n) (hB : B.det ≠ 0)
    (W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    expectedDualMass (p := p) B W =
      survivalCoefficient n p * nonzeroMass W (GFH26a.EuclideanDual.dual (euclideanLattice B)) +
      (1 - survivalCoefficient n p) *
        scaledNonzeroMass W (GFH26a.EuclideanDual.dual (euclideanLattice B)) p := by
  unfold expectedDualMass
  simp_rw [nonzeroMass_random_dual_eq B hB, red_sampleLift]
  change vectorExpectedMass (p := p) (fun z => W (dualCoordinateMap B hB z)) = _
  rw [vector_expected_mass_blend hn, nonzeroMass_dual_eq B hB,
    scaledNonzeroMass_dual_eq B hB]

theorem expected_dual_mass_le (hn : 1 ≤ n) (B : RationalBasis n) (hB : B.det ≠ 0)
    (W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    expectedDualMass (p := p) B W ≤
      (p : ℝ≥0∞)⁻¹ * nonzeroMass W (GFH26a.EuclideanDual.dual (euclideanLattice B)) +
        scaledNonzeroMass W (GFH26a.EuclideanDual.dual (euclideanLattice B)) p := by
  rw [expected_dual_mass_blend hn B hB W]
  exact add_le_add (mul_le_mul' (survivalCoefficient_lt_inv hn).le le_rfl)
    ((mul_le_mul' (tsub_le_self : 1 - survivalCoefficient n p ≤ 1) le_rfl).trans_eq
      (one_mul _))

private def rationalDualCoordinateEquiv (B : RationalBasis n) (hB : B.det ≠ 0) :
    (Fin n → ℤ) ≃ lattice (Analysis.dualBasis B) :=
  Equiv.ofBijective (fun z => ⟨latticeMap (Analysis.dualBasis B) z, ⟨z, rfl⟩⟩) (by
    constructor
    · intro z w h
      exact latticeMap_injective _ (Analysis.dualBasis_det_ne_zero hB) (congrArg Subtype.val h)
    · rintro ⟨ξ, z, rfl⟩
      exact ⟨z, rfl⟩)

/-- T03's actual normalized sinc Θ is precisely the concrete Euclidean dual
mass. This identity is independent of the L6 convergence input. -/
theorem nonzeroMass_sinc_eq_thetaENNReal (B : RationalBasis n) (hB : B.det ≠ 0)
    (R : ℝ) :
    nonzeroMass (fun y => ENNReal.ofReal
        (Analysis.sincWeight R ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) y)))
      (GFH26a.EuclideanDual.dual (euclideanLattice B)) = Analysis.thetaENNReal B R := by
  rw [nonzeroMass_dual_eq B hB]
  unfold Analysis.thetaENNReal
  rw [← (rationalDualCoordinateEquiv B hB).tsum_eq]
  unfold GFH26a.mass
  apply tsum_congr
  intro z
  have hz : latticeMap (Analysis.dualBasis B) z = 0 ↔ z = 0 :=
    map_eq_zero_iff _ (latticeMap_injective _ (Analysis.dualBasis_det_ne_zero hB))
  change (if z ∈ (⊤ : AddSubgroup (Fin n → ℤ)) ∧ z ≠ 0 then
      ENNReal.ofReal (Analysis.sincWeight R
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (dualCoordinateMap B hB z))) else 0) =
    ENNReal.ofReal (Analysis.thetaTerm B R ⟨latticeMap (Analysis.dualBasis B) z, ⟨z, rfl⟩⟩)
  rw [ofLp_dualCoordinateMap]
  simp only [Analysis.thetaTerm, hz, AddSubgroup.mem_top, true_and]
  by_cases hzz : z = 0 <;> simp [hzz, Analysis.dualCoordinate]

theorem sincWeight_nsmul (R : ℝ) (ξ : Fin n → ℝ) (p : ℕ) :
    Analysis.sincWeight R (p • ξ) = Analysis.sincWeight ((p : ℝ) * R) ξ := by
  unfold Analysis.sincWeight
  apply Finset.prod_congr rfl
  intro i hi
  congr 2
  simp only [Pi.smul_apply, nsmul_eq_mul]
  ring

/-- The forced Θ on `pL*` equals the existing Θ of `L` at width `pR`. -/
theorem scaledNonzeroMass_sinc_eq_thetaENNReal (B : RationalBasis n) (hB : B.det ≠ 0)
    (R : ℝ) :
    scaledNonzeroMass (fun y => ENNReal.ofReal
        (Analysis.sincWeight R ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) y)))
      (GFH26a.EuclideanDual.dual (euclideanLattice B)) p =
        Analysis.thetaENNReal B ((p : ℝ) * R) := by
  rw [← nonzeroMass_sinc_eq_thetaENNReal B hB]
  unfold scaledNonzeroMass nonzeroMass
  apply tsum_congr
  intro y
  simp only [map_nsmul, sincWeight_nsmul]

theorem expected_sinc_mass_le (hn : 1 ≤ n) (B : RationalBasis n) (hB : B.det ≠ 0)
    (R : ℝ) :
    expectedDualMass (p := p) B (fun y => ENNReal.ofReal
      (Analysis.sincWeight R ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) y))) ≤
      (p : ℝ≥0∞)⁻¹ * Analysis.thetaENNReal B R +
        Analysis.thetaENNReal B ((p : ℝ) * R) := by
  have he := expected_dual_mass_le (p := p) hn B hB (fun y => ENNReal.ofReal
    (Analysis.sincWeight R ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) y)))
  simpa only [nonzeroMass_sinc_eq_thetaENNReal B hB,
    scaledNonzeroMass_sinc_eq_thetaENNReal B hB] using he

theorem nonzeroMass_random_dual_le (B : RationalBasis n) (hB : B.det ≠ 0)
    (W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (u : Fin n → ℤ) :
    nonzeroMass W (GFH26a.EuclideanDual.dual (euclideanSuperlattice B p u)) ≤
      nonzeroMass W (GFH26a.EuclideanDual.dual (euclideanLattice B)) := by
  rw [nonzeroMass_random_dual_eq B hB, nonzeroMass_dual_eq B hB]
  unfold GFH26a.mass
  apply ENNReal.tsum_le_tsum
  intro z
  split_ifs <;> simp_all

/-- Expanding `toReal` yields the actual finite real average; total mass
finiteness supplies every sample's finiteness by dual-lattice inclusion. -/
theorem expectedDualMass_toReal (B : RationalBasis n) (hB : B.det ≠ 0)
    (W : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hW : nonzeroMass W (GFH26a.EuclideanDual.dual (euclideanLattice B)) ≠ ⊤) :
    (expectedDualMass (p := p) B W).toReal =
      (1 / ((p ^ n - 1 : ℕ) : ℝ)) *
        ∑ u ∈ Finset.univ.erase (0 : GFH26a.V n p),
          (nonzeroMass W (GFH26a.EuclideanDual.dual
            (euclideanSuperlattice B p (sampleLift u)))).toReal := by
  unfold expectedDualMass
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
  congr 1
  apply ENNReal.toReal_sum
  intro u hu
  exact ne_top_of_le_ne_top hW (nonzeroMass_random_dual_le B hB W (sampleLift u))

theorem expected_sinc_mass_le_real (L6 : Literature.BoxPeriodization)
    (hn : 1 ≤ n) (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    (expectedDualMass (p := p) B (fun y => ENNReal.ofReal
      (Analysis.sincWeight R ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) y)))).toReal ≤
      (p : ℝ)⁻¹ * Analysis.theta B R + Analysis.theta B ((p : ℝ) * R) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := Analysis.thetaENNReal_ne_top L6 B hB _ (mul_pos hp hR)
  have hpi : (p : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [(Fact.out : p.Prime).ne_zero]
  have hmul := ENNReal.mul_ne_top hpi (Analysis.thetaENNReal_ne_top L6 B hB R hR)
  have he := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hmul, h1⟩)
    (expected_sinc_mass_le (p := p) hn B hB R)
  simpa only [ENNReal.toReal_add hmul h1,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Analysis.thetaENNReal_toReal L6 B hB R hR,
    Analysis.thetaENNReal_toReal L6 B hB _ (mul_pos hp hR)] using he

end LinftySVP.Superlattice
