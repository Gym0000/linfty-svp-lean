import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The half-open coefficient cells used in Ban93 (1.1)

The Fourier coefficient is integrated over `(0,1]ⁿ` by Mathlib's unit
torus convention. Its integer translates give an exact partition.
-/

noncomputable section

namespace LinftySVP.Layered.Proofs.Banaszczyk

open MeasureTheory
variable {n : ℕ}

/-- The integer translate of the unit cube in coefficient space. -/
def cell (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)}

/-- Ban93 (1.1), measurable partition underlying unfolding of the coefficient integral. -/
theorem cell_partition :
    (∀ z : Fin n → ℤ, MeasurableSet (cell z)) ∧
    Pairwise (fun z w : Fin n → ℤ => Disjoint (cell z) (cell w)) ∧
    (⋃ z : Fin n → ℤ, cell z) = Set.univ := by
  refine ⟨fun z => MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc), ?_, ?_⟩
  · intro z w hzw
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hc (v : Fin n → ℤ) (hv : x ∈ cell v) (i) : ⌈x i⌉ = v i + 1 :=
      Int.ceil_eq_iff.mpr (by simpa using hv i)
    exact hzw (funext fun i => by have h := (hc z hx i).symm.trans (hc w hy i); omega)
  · apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨fun i => ⌈x i⌉ - 1, ?_⟩
    intro i
    simp only [Set.mem_Ioc, Int.cast_sub, Int.cast_one, sub_add_cancel]
    exact ⟨by linarith [Int.ceil_lt_add_one (x i)], Int.le_ceil (x i)⟩

/-- Ban93 (1.1), translation of a single cell integral. Used for a coefficient and its norm. -/
theorem integral_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin n → ℝ) → E) (z : Fin n → ℤ) :
    (∫ x in cell z, f x) = ∫ x in cell (0 : Fin n → ℤ), f ((fun i => (z i : ℝ)) + x) := by
  let v : Fin n → ℝ := fun i => (z i : ℝ)
  have he : (fun x => v + x) ⁻¹' cell z = cell 0 := by
    ext x
    change (∀ i, v i + x i ∈ Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)) ↔ _
    simp [v, cell, Set.mem_Ioc]
  have ht := (measurePreserving_add_left (volume : Measure (Fin n → ℝ)) v).setIntegral_preimage_emb
    (measurableEmbedding_addLeft _) f (cell z)
  rw [he] at ht
  exact ht.symm

/-- Ban93 (1.1), moving the integer sum through the fundamental-cell integral. -/
theorem integral_cell_tsum {f : (Fin n → ℝ) → ℂ} (hf : Integrable f) :
    (∫ x in cell (0 : Fin n → ℤ), ∑' z : Fin n → ℤ, f ((fun i => (z i : ℝ)) + x)) = ∫ x, f x := by
  obtain ⟨hm, hd, hu⟩ := cell_partition (n := n)
  have hnorm := hasSum_integral_iUnion hm hd (hf.norm.integrableOn (s := ⋃ z, cell z))
  rw [hu, setIntegral_univ] at hnorm
  have hs : Summable (fun z : Fin n → ℤ =>
      ∫ x in cell (0 : Fin n → ℤ), ‖f ((fun i => (z i : ℝ)) + x)‖) := by
    exact hnorm.summable.congr (integral_cell (fun x => ‖f x‖))
  let F (z : Fin n → ℤ) (x : Fin n → ℝ) := f ((fun i => (z i : ℝ)) + x)
  have hFi (z : Fin n → ℤ) : Integrable (F z) (volume.restrict (cell (0 : Fin n → ℤ))) :=
    (hf.comp_add_left (fun i => (z i : ℝ))).integrableOn
  calc
    _ = ∑' z, ∫ x in cell (0 : Fin n → ℤ), F z x :=
      (integral_tsum_of_summable_integral_norm (F := F) hFi hs).symm
    _ = ∑' z, ∫ x in cell z, f x := tsum_congr fun z => (integral_cell f z).symm
    _ = _ := by simpa only [hu, setIntegral_univ] using
        (hasSum_integral_iUnion hm hd (hf.integrableOn (s := ⋃ z, cell z))).tsum_eq

end LinftySVP.Layered.Proofs.Banaszczyk
