import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volume of an injective map with countably many affine pieces

Each piece has the same linear part. Translation invariance, the determinant
formula, and countable additivity suffice to compute the volume of the image.
-/

noncomputable section

namespace LinftySVP.Layered.Proofs.CubeSlices

open Set MeasureTheory
open scoped Pointwise

variable {n : ℕ}
local notation "E" => Fin n → ℝ

theorem volume_affine_pieces {U : Set E} (hU : MeasurableSet U)
    {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (label : U → ι) (hl : Measurable label) (c : ι → E)
    (L : E →ₗ[ℝ] E) (hL : LinearMap.det L ≠ 0)
    (f : U → E) (hf : Function.Injective f)
    (he : ∀ x, f x = c (label x) + L x) :
    MeasurableSet (range f) ∧
      volume (range f) = ENNReal.ofReal |LinearMap.det L| * volume U := by
  classical
  let A (i : ι) := {x : U | label x = i}
  let P (i : ι) := Subtype.val '' A i
  let Q (i : ι) := f '' A i
  have hP (i : ι) : MeasurableSet (P i) :=
    hU.subtype_image (hl (measurableSet_singleton i))
  have hcover (g : U → E) : range g = ⋃ i, g '' A i := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_iUnion.mpr ⟨label x, x, rfl, rfl⟩
    · rintro hz
      obtain ⟨i, x, _, rfl⟩ := mem_iUnion.mp hz
      exact ⟨x, rfl⟩
  have hdisj (g : U → E) (hg : Function.Injective g) :
      Pairwise (fun i j => Disjoint (g '' A i) (g '' A j)) := by
    intro i j hij
    exact disjoint_image_of_injective hg (disjoint_left.mpr fun _ hxi hxj =>
      hij (hxi.symm.trans hxj))
  have hQP (i : ι) : Q i = c i +ᵥ (L '' P i) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨L x, ⟨x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      change c i + L x = f x
      rw [he, show label x = i from hx]
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change f x = c i + L x
      rw [he, show label x = i from hx]
  have hQ (i : ι) : MeasurableSet (Q i) := by
    rw [hQP]
    apply (Homeomorph.addLeft (c i)).measurableEmbedding.measurableSet_image'
    exact (L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image'
      (hP i)
  have hvol (i : ι) : volume (Q i) = ENNReal.ofReal |LinearMap.det L| * volume (P i) := by
    rw [hQP, measure_vadd, volume.addHaar_image_linearMap]
  have hsource : U = ⋃ i, P i := (Subtype.range_coe (s := U)).symm.trans (hcover Subtype.val)
  rw [hcover f]
  refine ⟨MeasurableSet.iUnion hQ, ?_⟩
  rw [measure_iUnion (hdisj f hf) hQ]
  change (∑' i, volume (Q i)) = _
  have hvP : volume U = ∑' i, volume (P i) :=
    (congrArg volume hsource).trans (measure_iUnion (hdisj Subtype.val Subtype.val_injective) hP)
  rw [hvP, ← ENNReal.tsum_mul_left]
  exact tsum_congr hvol

end LinftySVP.Layered.Proofs.CubeSlices
