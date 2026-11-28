import LinftySVP.Lattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import LinftySVP.Layered.Proofs.CubeMinkowskiSlices
import LinftySVP.Layered.Proofs.CubeMinkowskiVolume

/-!
# Packing the deformed cube in the rational column lattice

The minimum-sum basis has a common denominator for its lengths. In basis
coordinates, at each integer level we keep the coordinates whose cleared length
exceeds that level and complete them to a point of the open unit cube. The sum
of those completions, divided by the denominator, deforms the cube into a
lattice packing. On each measurable piece its determinant is the product of
the basis lengths. Blichfeldt's principle bounds that product by the covolume.
-/

noncomputable section

namespace LinftySVP.Layered.Proofs

open Set MeasureTheory
open scoped BigOperators Pointwise

variable {n : ℕ}

namespace CubeSlices

variable {T : ℕ} {U : Set (Fin n → ℝ)}

/-- Volume change for the sum of the slice representatives. -/
theorem volume_deform (hU : IsOpen U) (l : Fin n → Fin T) {a : ℝ} (ha : 0 < a)
    (hl : ∀ j, 0 < (l j : ℕ)) :
    MeasurableSet (range (deform hU l a)) ∧ volume (range (deform hU l a)) =
      ENNReal.ofReal (∏ j, (a * (l j : ℕ))) * volume U := by
  classical
  let d (j : Fin n) : ℝ := a * (l j : ℕ)
  let L := (Matrix.diagonal d).toLin'
  have hdet : LinearMap.det L = ∏ j, d j := by
    simp only [L, LinearMap.det_toLin', Matrix.det_diagonal]
  have hpos : 0 < ∏ j, d j := Finset.prod_pos (fun j _ => mul_pos ha (by exact_mod_cast hl j))
  let c (p : Fin T → ℕ) (j : Fin n) := a *
    ∑ k, if k < l j then 0 else TopologicalSpace.denseSeq (Fin n → ℝ) (p k) j
  have hp := volume_affine_pieces hU.measurableSet
    (fun x k => sampleIndex hU l x k) (Measurable.of_eval (measurable_sampleIndex hU l))
    c L (hdet.trans_ne hpos.ne') (deform hU l a) (deform_injective hU l ha hl) (by
      intro x
      funext j
      simp only [Pi.add_apply, L, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      exact (deform_piece hU l a x j).trans (add_comm _ _))
  rwa [hdet, abs_of_pos hpos] at hp

/-- A pair on the same higher slices has strictly bounded physical difference.
The open cube enters through the strict diameter bound on its pairs. -/
theorem norm_deform_sub_lt (hU : IsOpen U) (l : Fin n → Fin T) {a : ℝ} (ha : 0 < a)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hd : ∀ u ∈ U, ∀ v ∈ U, ‖e u - e v‖ < 1)
    (x y : U) (j : Fin n) (hj : 0 < (l j : ℕ))
    (h : ∀ i, l j < l i → (x : Fin n → ℝ) i = (y : Fin n → ℝ) i) :
    ‖e (deform hU l a x - deform hU l a y)‖ < a * (l j : ℕ) := by
  rw [deform_sub hU l a x y j h, map_smul, map_sum, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  apply mul_lt_mul_of_pos_left _ ha
  calc
    _ ≤ ∑ k ∈ Finset.Iio (l j), ‖e (sample hU l x k - sample hU l y k)‖ := norm_sum_le _ _
    _ < ∑ _k ∈ Finset.Iio (l j), (1 : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by simpa [Fin.card_Iio] using hj))
      intro k _
      rw [map_sub]
      exact hd _ (sample_mem hU l x k) _ (sample_mem hU l y k)
    _ = _ := by simp [Fin.card_Iio]

private def unitCube (n : ℕ) : Set (Fin n → ℝ) := univ.pi fun _ => Ioo 0 1

private theorem isOpen_unitCube (n : ℕ) : IsOpen (unitCube n) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  simp [unitCube, Real.volume_pi_Ioo]

private theorem norm_sub_unitCube_lt {u v : Fin n → ℝ} (hu : u ∈ unitCube n) (hv : v ∈ unitCube n) :
    ‖u - v‖ < 1 := by
  apply (pi_norm_lt_iff zero_lt_one).mpr
  intro j
  obtain ⟨hu0, hu1⟩ := hu j (mem_univ j)
  obtain ⟨hv0, hv1⟩ := hv j (mem_univ j)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- A measurable packing by this column lattice occupies at most its covolume. -/
theorem volume_le_fundamentalDomain_of_packing (B : RationalBasis n) (hB : B.det ≠ 0)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hp : ∀ p ∈ S, ∀ q ∈ S, p - q ∈ realLattice B → p = q) :
    volume S ≤ volume (ZSpan.fundamentalDomain (realVectorBasis B hB)) := by
  let G := (Submodule.span ℤ (range ⇑(realVectorBasis B hB))).toAddSubgroup
  have : Countable G := by
    change Countable (Submodule.span ℤ (range ⇑(realVectorBasis B hB)))
    infer_instance
  have hfund := ZSpan.isAddFundamentalDomain' (realVectorBasis B hB) volume
  by_contra! hvol
  obtain ⟨u, v, huv, hover⟩ :=
    exists_pair_mem_lattice_not_disjoint_vadd hfund hS.nullMeasurableSet hvol
  obtain ⟨_, ⟨p, hpS, rfl⟩, q, hqS, he⟩ := Set.not_disjoint_iff.mp hover
  change (v : Fin n → ℝ) + q = (u : Fin n → ℝ) + p at he
  have hmem (w : G) : (w : Fin n → ℝ) ∈ realLattice B := by
    rw [realLattice_eq_span_basis B hB]
    exact w.property
  have hd : p - q = (v : Fin n → ℝ) - u := sub_eq_sub_iff_add_eq_add.mpr (by
    simpa [add_comm] using he.symm)
  rw [hp p hpS q hqS (hd ▸ (realLattice B).sub_mem (hmem v) (hmem u))] at he
  exact huv (Subtype.ext (add_right_cancel he).symm)

/-- With a basis satisfying the exchange inequality, the deformed open unit cube
packs the lattice and has volume equal to the product of its basis lengths. -/
theorem basis_product_le_fundamentalDomain_volume (B : RationalBasis n) (hB : B.det ≠ 0)
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (l : Fin n → Fin T) {a : ℝ} (ha : 0 < a)
    (hl : ∀ j, 0 < (l j : ℕ)) (hs : ∀ j, a * (l j : ℕ) = ‖b j‖)
    (hmin : ∀ z ∈ realLattice B, ∀ j, b.equivFun z j ≠ 0 → ‖b j‖ ≤ ‖z‖) :
    ENNReal.ofReal (∏ j, ‖b j‖) ≤ volume (ZSpan.fundamentalDomain (realVectorBasis B hB)) := by
  let e := b.equivFun.symm
  let U := e ⁻¹' unitCube n
  have hU : IsOpen U := (isOpen_unitCube n).preimage e.toContinuousLinearEquiv.continuous
  let f := deform hU l a
  let S := e '' range f
  obtain ⟨hf, hvol⟩ := volume_deform hU l ha hl
  have hS : MeasurableSet S :=
    e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image' hf
  have hdiam (u : Fin n → ℝ) (hu : u ∈ U) (v : Fin n → ℝ) (hv : v ∈ U) :
      ‖e u - e v‖ < 1 := norm_sub_unitCube_lt hu hv
  have hp : ∀ p ∈ S, ∀ q ∈ S, p - q ∈ realLattice B → p = q := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩ hz
    by_contra hne
    have hxy : x ≠ y := by rintro rfl; exact hne rfl
    obtain ⟨j, hj, ht⟩ := exists_last_difference l hxy
    have hcoord : b.equivFun (e (f x) - e (f y)) j ≠ 0 := by
      rw [map_sub, show b.equivFun (e (f x)) = f x from b.equivFun.apply_symm_apply _,
        show b.equivFun (e (f y)) = f y from b.equivFun.apply_symm_apply _]
      rw [show (f x - f y) j = _ from deform_sub_coord hU l a x y j ht]
      exact mul_ne_zero (mul_pos ha (by exact_mod_cast hl j)).ne' (sub_ne_zero.mpr hj)
    have hsmall := norm_deform_sub_lt hU l ha e hdiam x y j (hl j) ht
    rw [map_sub, hs] at hsmall
    exact (hmin _ hz j hcoord).not_gt hsmall
  let c := ENNReal.ofReal |LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|
  have hc : c * volume U = 1 := calc
    _ = volume (e '' U) := (volume.addHaar_image_linearMap e.toLinearMap U).symm
    _ = volume (unitCube n) := congrArg volume (e.surjective.image_preimage (unitCube n))
    _ = 1 := volume_unitCube n
  have hprod : volume S = ENNReal.ofReal (∏ j, ‖b j‖) := calc
    _ = c * volume (range f) := volume.addHaar_image_linearMap e.toLinearMap _
    _ = ENNReal.ofReal (∏ j, ‖b j‖) * (c * volume U) := by
      dsimp only [f]
      rw [hvol]
      simp_rw [hs]
      ac_rfl
    _ = _ := by rw [hc, mul_one]
  rw [← hprod]
  exact volume_le_fundamentalDomain_of_packing B hB hS hp

end CubeSlices

end LinftySVP.Layered.Proofs
