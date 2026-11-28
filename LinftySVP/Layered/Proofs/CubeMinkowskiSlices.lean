import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Interval.Finset.Fin

/-!
# Deforming an open set along the flag of integer length levels

At level `k` a slice fixes all coordinates whose length level exceeds `k`.
An open slice contains a point with its free coordinates taken from a fixed
dense sequence. The first such choice varies measurably and depends only on
the fixed coordinates.
-/

noncomputable section

namespace LinftySVP.Layered.Proofs.CubeSlices

open Set MeasureTheory TopologicalSpace
open scoped BigOperators

variable {n T : ℕ}

def fill (l : Fin n → Fin T) (k : Fin T) (x q : Fin n → ℝ) : Fin n → ℝ :=
  fun j => if k < l j then x j else q j

private theorem continuous_fill_left (l : Fin n → Fin T) (k : Fin T) (q : Fin n → ℝ) :
    Continuous (fun x => fill l k x q) := by
  apply continuous_pi
  intro j
  by_cases h : k < l j <;> simp only [fill, h, ite_true, ite_false]
  · exact continuous_apply j
  · exact continuous_const

private theorem continuous_fill_right (l : Fin n → Fin T) (k : Fin T) (x : Fin n → ℝ) :
    Continuous (fill l k x) := by
  apply continuous_pi
  intro j
  by_cases h : k < l j <;> simp only [fill, h, ite_true, ite_false]
  · exact continuous_const
  · exact continuous_apply j

variable {U : Set (Fin n → ℝ)} (hU : IsOpen U) (l : Fin n → Fin T)

include hU in
private theorem exists_sample (x : U) (k : Fin T) :
    ∃ i, fill l k x (denseSeq (Fin n → ℝ) i) ∈ U := by
  apply (denseRange_denseSeq (Fin n → ℝ)).exists_mem_open (hU.preimage (continuous_fill_right l k x))
  refine ⟨x, ?_⟩
  change fill l k x x ∈ U
  rw [show fill l k x x = x from by funext j; simp [fill]]
  exact x.property

/-- Index in the dense sequence of free coordinates for the selected point. -/
def sampleIndex (hU : IsOpen U) (l : Fin n → Fin T) (x : U) (k : Fin T) : ℕ := by
  classical
  exact Nat.find (exists_sample hU l x k)

theorem measurable_sampleIndex (k : Fin T) : Measurable (fun x : U => sampleIndex hU l x k) := by
  classical
  apply measurable_find (fun x => exists_sample hU l x k)
  intro i
  exact hU.measurableSet.preimage
    ((continuous_fill_left l k (denseSeq (Fin n → ℝ) i)).comp continuous_subtype_val).measurable

def sample (x : U) (k : Fin T) : Fin n → ℝ :=
  fill l k x (denseSeq (Fin n → ℝ) (sampleIndex hU l x k))

theorem sample_mem (x : U) (k : Fin T) : sample hU l x k ∈ U := by
  classical
  exact Nat.find_spec (exists_sample hU l x k)

theorem sample_apply_fixed (x : U) {k : Fin T} {j : Fin n} (h : k < l j) :
    sample hU l x k j = x.val j := by simp [sample, fill, h]

theorem sample_eq_of_agree (x y : U) (k : Fin T)
    (h : ∀ j, k < l j → x.val j = y.val j) :
    sample hU l x k = sample hU l y k := by
  classical
  have he (q : Fin n → ℝ) : fill l k x q = fill l k y q := by
    funext j
    by_cases hj : k < l j <;> simp [fill, hj, h]
  have hi : sampleIndex hU l x k = sampleIndex hU l y k := by
    apply Nat.find_congr'
    intro i
    rw [he]
  rw [sample, sample, hi, he]

/-- The sum of slice representatives, with one unit of dilation per length level. -/
def deform (a : ℝ) (x : U) : Fin n → ℝ := a • ∑ k, sample hU l x k

/-- For distinct points choose a differing coordinate with maximal length level. -/
theorem exists_last_difference {x y : U} (hxy : x ≠ y) :
    ∃ j, x.val j ≠ y.val j ∧ ∀ i, l j < l i → x.val i = y.val i := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i => x.val i ≠ y.val i
  have hs : s.Nonempty := by
    by_contra! h
    apply hxy
    apply Subtype.ext
    funext i
    by_contra hne
    have hi : i ∈ s := by simpa [s] using hne
    rw [h] at hi
    exact Finset.notMem_empty i hi
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image l hs
  refine ⟨j, (Finset.mem_filter.mp hj).2, ?_⟩
  intro i hi
  by_contra hne
  exact hi.not_ge (hmax i (by simpa [s] using hne))

theorem deform_sub (a : ℝ) (x y : U) (j : Fin n)
    (h : ∀ i, l j < l i → x.val i = y.val i) :
    deform hU l a x - deform hU l a y =
      a • ∑ k ∈ Finset.Iio (l j), (sample hU l x k - sample hU l y k) := by
  unfold deform
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  have hle : l j ≤ k := le_of_not_gt (fun hlt => hk (Finset.mem_Iio.mpr hlt))
  exact sub_eq_zero.mpr (sample_eq_of_agree hU l x y k fun i hi => h i (hle.trans_lt hi))

theorem deform_sub_coord (a : ℝ) (x y : U) (j : Fin n)
    (h : ∀ i, l j < l i → x.val i = y.val i) :
    (deform hU l a x - deform hU l a y) j =
      (a * (l j : ℕ)) * (x.val j - y.val j) := by
  rw [deform_sub hU l a x y j h, Pi.smul_apply, Finset.sum_apply]
  simp only [Pi.sub_apply, smul_eq_mul]
  have he (k : Fin T) (hk : k ∈ Finset.Iio (l j)) :
      sample hU l x k j - sample hU l y k j = x.val j - y.val j := by
    rw [sample_apply_fixed hU l x (Finset.mem_Iio.mp hk),
      sample_apply_fixed hU l y (Finset.mem_Iio.mp hk)]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  ring

theorem deform_injective {a : ℝ} (ha : 0 < a) (hl : ∀ j, 0 < (l j : ℕ)) :
    Function.Injective (deform hU l a) := by
  intro x y he
  by_contra hxy
  obtain ⟨j, hj, ht⟩ := exists_last_difference l hxy
  have hz := deform_sub_coord hU l a x y j ht
  rw [he, sub_self, Pi.zero_apply] at hz
  have hp : (0 : ℝ) < a * (l j : ℕ) := mul_pos ha (by exact_mod_cast hl j)
  exact (mul_ne_zero hp.ne' (sub_ne_zero.mpr hj)) hz.symm

/-- On a fixed set of choices, the deformation is diagonal plus a translation. -/
theorem deform_piece (a : ℝ) (x : U) (j : Fin n) :
    deform hU l a x j =
      (a * (l j : ℕ)) * x.val j +
      a * ∑ k, (if k < l j then 0 else denseSeq (Fin n → ℝ) (sampleIndex hU l x k) j) := by
  have he (k : Fin T) : sample hU l x k j =
      (if k < l j then x.val j else 0) +
      (if k < l j then 0 else denseSeq (Fin n → ℝ) (sampleIndex hU l x k) j) := by
    by_cases hk : k < l j <;> simp [sample, fill, hk]
  have hsum : (∑ k : Fin T, if k < l j then x.val j else 0) =
      (l j : ℕ) * x.val j := by
    rw [← Finset.sum_filter]
    rw [show Finset.univ.filter (fun k : Fin T => k < l j) = Finset.Iio (l j) from
      by ext k; simp]
    simp [Fin.card_Iio, nsmul_eq_mul]
  simp only [deform, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, he,
    Finset.sum_add_distrib, hsum]
  ring

end LinftySVP.Layered.Proofs.CubeSlices
