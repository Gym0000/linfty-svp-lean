import LinftySVP.Lattice.Basic
import LinftySVP.Grid.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The actual grid modulo a rational column lattice

The quotient is formed inside `grid n δ`; it is not an abstract finite type
with an assumed cardinality. The relative-index determinant theorem supplies
the cardinality and, in particular, proves finiteness.
-/

noncomputable section

namespace LinftySVP.Grid

variable {n : ℕ}

/-- The rational vector-space basis given by the columns of `B`. -/
def rationalVectorBasis (B : RationalBasis n) (hB : B.det ≠ 0) :
    Module.Basis (Fin n) ℚ (Fin n → ℚ) :=
  (Pi.basisFun ℚ (Fin n)).map
    (Matrix.toLinearEquiv (Pi.basisFun ℚ (Fin n)) B (isUnit_iff_ne_zero.mpr hB))

@[simp] theorem rationalVectorBasis_apply (B : RationalBasis n) (hB : B.det ≠ 0)
    (j i : Fin n) : rationalVectorBasis B hB j i = B i j := by
  change Matrix.toLin (Pi.basisFun ℚ (Fin n)) (Pi.basisFun ℚ (Fin n)) B
    ((Pi.basisFun ℚ (Fin n)) j) i = _
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply, Pi.basisFun_apply,
    Matrix.mulVec_single_one]
  rfl

theorem latticeSubgroup_eq_closure_basis (B : RationalBasis n) (hB : B.det ≠ 0) :
    latticeSubgroup B = AddSubgroup.closure (Set.range (rationalVectorBasis B hB)) := by
  have hc : FasterSVP.GDD26.col B = rationalVectorBasis B hB := by
    funext j i
    exact (rationalVectorBasis_apply B hB j i).symm
  have hs := latticeModule_eq_span B
  rw [hc] at hs
  change (latticeModule B).toAddSubgroup = _
  rw [hs, Submodule.span_int_eq_addSubgroupClosure]

/-- The usual coordinate basis scaled by the nonzero grid spacing. -/
def gridVectorBasis (δ : ℚ) (hδ : δ ≠ 0) :
    Module.Basis (Fin n) ℚ (Fin n → ℚ) :=
  (Pi.basisFun ℚ (Fin n)).map (LinearEquiv.smulOfNeZero ℚ (Fin n → ℚ) δ hδ)

@[simp] theorem gridVectorBasis_apply (δ : ℚ) (hδ : δ ≠ 0) (j : Fin n) :
    gridVectorBasis (n := n) δ hδ j = δ • Pi.single j 1 := by
  simp [gridVectorBasis, Module.Basis.map_apply, Pi.basisFun_apply]

theorem grid_eq_closure_basis (δ : ℚ) (hδ : δ ≠ 0) :
    grid n δ = AddSubgroup.closure (Set.range (gridVectorBasis δ hδ)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨k, hk⟩ := mem_grid_iff.mp hx
    have he : x = ∑ j, k j • gridVectorBasis δ hδ j := by
      ext i
      simpa [gridVectorBasis_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul] using (hk i).symm
    rw [he]
    apply AddSubgroup.sum_mem
    intro j _
    apply AddSubgroup.zsmul_mem
    exact AddSubgroup.subset_closure (Set.mem_range_self j)
  · apply (AddSubgroup.closure_le (grid n δ)).mpr
    rintro _ ⟨j, rfl⟩ i
    refine ⟨if i = j then 1 else 0, ?_⟩
    simp [gridVectorBasis_apply, Pi.smul_apply, Pi.single_apply, eq_comm]

/-- The lattice as a subgroup of the grid (intersection if containment is absent). -/
def latticeInGrid (B : RationalBasis n) (δ : ℚ) : AddSubgroup (grid n δ) :=
  (latticeSubgroup B).comap (grid n δ).subtype

/-- Actual additive quotient `δℤⁿ / Γ`. Results about the determinant require `Γ ≤ δℤⁿ`. -/
abbrev GridQuotient (B : RationalBasis n) (δ : ℚ) :=
  (grid n δ) ⧸ latticeInGrid B δ

/-- Canonical class of a grid point. -/
def classOf (B : RationalBasis n) (δ : ℚ) : (grid n δ) →+ GridQuotient B δ :=
  QuotientAddGroup.mk' (latticeInGrid B δ)

@[simp] theorem classOf_eq_iff (B : RationalBasis n) (δ : ℚ) (x y : grid n δ) :
    classOf B δ x = classOf B δ y ↔ (x : Fin n → ℚ) - y ∈ lattice B := by
  exact QuotientAddGroup.eq_iff_sub_mem

theorem classOf_surjective (B : RationalBasis n) (δ : ℚ) :
    Function.Surjective (classOf B δ) := QuotientAddGroup.mk'_surjective _

theorem gridBasis_det_latticeBasis (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hδ : δ ≠ 0) :
    (gridVectorBasis δ hδ).det (rationalVectorBasis B hB) = B.det / δ ^ n := by
  rw [gridVectorBasis, Module.Basis.det_map, Module.Basis.det_apply]
  have hm : (Pi.basisFun ℚ (Fin n)).toMatrix
      ((LinearEquiv.smulOfNeZero ℚ (Fin n → ℚ) δ hδ).symm ∘
        rationalVectorBasis B hB) = δ⁻¹ • B := by
    ext i j
    simp [Module.Basis.toMatrix_apply, Function.comp_def,
      LinearEquiv.smulOfNeZero, LinearEquiv.smulOfUnit,
      Units.smul_def, Pi.smul_apply, smul_eq_mul]
  rw [hm, Matrix.det_smul]
  simp [div_eq_mul_inv, mul_comm]

/-- Cardinality is derived from the two genuine rational bases and their integer spans. -/
theorem card_gridQuotient_rat (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ grid n δ) :
    (Nat.card (GridQuotient B δ) : ℚ) = |B.det| / δ ^ n := by
  have hi := AddSubgroup.relIndex_eq_abs_det (latticeSubgroup B) (grid n δ) hgrid
    (rationalVectorBasis B hB) (gridVectorBasis δ hδ.ne')
    (latticeSubgroup_eq_closure_basis B hB) (grid_eq_closure_basis δ hδ.ne')
  change (Nat.card (GridQuotient B δ) : ℚ) = _ at hi
  rw [gridBasis_det_latticeBasis, abs_div, abs_of_pos (pow_pos hδ n)] at hi
  exact hi

theorem card_gridQuotient (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ grid n δ) :
    (Nat.card (GridQuotient B δ) : ℝ) = covolume B / (δ : ℝ) ^ n := by
  unfold covolume
  exact_mod_cast card_gridQuotient_rat B hB δ hδ hgrid

theorem card_gridQuotient_pos (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ grid n δ) :
    0 < Nat.card (GridQuotient B δ) := by
  have hp : (0 : ℚ) < Nat.card (GridQuotient B δ) := by
    rw [card_gridQuotient_rat B hB δ hδ hgrid]
    exact div_pos (abs_pos.mpr hB) (pow_pos hδ n)
  exact_mod_cast hp

theorem finite_gridQuotient (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ grid n δ) :
    Finite (GridQuotient B δ) :=
  Nat.finite_of_card_ne_zero (card_gridQuotient_pos B hB δ hδ hgrid).ne'

/-- Finite uniform expectation, with its normalization explicit. -/
def uniformAverage (α : Type*) [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

theorem uniformAverage_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) :
    uniformAverage α (fun a => f (e a)) = uniformAverage β f := by
  rw [uniformAverage, uniformAverage, e.sum_comp, Fintype.card_congr e]

/-- The shear used to turn a pair of cosets into jointly uniform subcosets. -/
def pairShear (A : Type*) [AddCommGroup A] : A × A ≃ A × A where
  toFun ca := (ca.2, ca.2 - ca.1)
  invFun ab := (ab.1 - ab.2, ab.1)
  left_inv ca := by ext <;> simp
  right_inv ab := by ext <;> simp

theorem uniformAverage_pairShear {A : Type*} [AddCommGroup A] [Fintype A]
    (f : A × A → ℝ) :
    uniformAverage (A × A) (fun ca => f (ca.2, ca.2 - ca.1)) =
      uniformAverage (A × A) f := uniformAverage_equiv (pairShear A) f

/-- The ideal uniform reference distribution on an arbitrary nonempty finite type. -/
def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

@[simp] theorem uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ENNReal)⁻¹ := rfl

/-- The real finite average agrees with expectation under the uniform PMF. -/
theorem uniformPMF_expectation (α : Type*) [Fintype α] [Nonempty α] (f : α → ℝ) :
    (∑ a, (uniformPMF α a).toReal * f a) = uniformAverage α f := by
  simp [uniformAverage, div_eq_mul_inv, ← Finset.sum_mul, mul_comm]

theorem uniformPMF_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (uniformPMF α).map e = uniformPMF β := by
  classical
  ext b
  simp only [PMF.map_apply, uniformPMF_apply, tsum_fintype]
  rw [e.sum_comp (fun b' => if b = b' then (Fintype.card α : ENNReal)⁻¹ else 0)]
  simp [Fintype.card_congr e]

end LinftySVP.Grid
