import Mathlib

/-! # Finite geometry used by the weighted cube bound

These definitions concern real coordinates. Algorithmic rational coordinates are
embedded in this space only when the geometric estimates are applied.
-/

noncomputable section

namespace LinftySVP.Geometry

/-- The nonnegative triangular weight of radius `r`. -/
def tent (r x : ℝ) : ℝ := max (r - |x|) 0

/-- Distinct points on a line have distance at least one. -/
def OneSeparated (P : Finset ℝ) : Prop :=
  (P : Set ℝ).Pairwise (fun x y => 1 ≤ |x - y|)

/-- Distinct points differ by at least one in some coordinate. -/
def CubeSeparated {ι : Type*} (P : Finset (ι → ℝ)) : Prop :=
  (P : Set (ι → ℝ)).Pairwise (fun x y => ∃ i, 1 ≤ |x i - y i|)

@[simp] theorem tent_nonneg (r x : ℝ) : 0 ≤ tent r x := le_max_right _ _

@[simp] theorem tent_neg (r x : ℝ) : tent r (-x) = tent r x := by
  simp [tent]

theorem tent_eq_zero_of_le_abs {r x : ℝ} (h : r ≤ |x|) : tent r x = 0 := by
  exact max_eq_right (sub_nonpos.mpr h)

/-- Two points in the same half-open interval are closer than its width.

The strict upper endpoint is essential: two endpoints of a closed interval of
width one would be allowed in a separated set.
-/
theorem abs_sub_lt_of_mem_Ico {a b x y : ℝ}
    (hx : x ∈ Set.Ico a b) (hy : y ∈ Set.Ico a b) :
    |x - y| < b - a := by
  apply abs_lt.mpr
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem abs_sub_lt_one_of_mem_unit_Ico {a x y : ℝ}
    (hx : x ∈ Set.Ico a (a + 1)) (hy : y ∈ Set.Ico a (a + 1)) :
    |x - y| < 1 := by
  simpa using abs_sub_lt_of_mem_Ico hx hy

theorem OneSeparated.mono {P Q : Finset ℝ} (hQ : OneSeparated Q)
    (hPQ : P ⊆ Q) : OneSeparated P := by
  intro x hx y hy hne
  exact hQ (hPQ hx) (hPQ hy) hne

/-- A half-open unit cube contains at most one point of a cube-separated set. -/
theorem CubeSeparated.eq_of_mem_unit_cube {ι : Type*}
    {P : Finset (ι → ℝ)} (hP : CubeSeparated P) {x y : ι → ℝ}
    (hx : x ∈ P) (hy : y ∈ P) (a : ι → ℝ)
    (hxa : ∀ i, x i ∈ Set.Ico (a i) (a i + 1))
    (hya : ∀ i, y i ∈ Set.Ico (a i) (a i + 1)) : x = y := by
  by_contra hne
  obtain ⟨i, hi⟩ := hP hx hy hne
  exact (not_lt_of_ge hi) (abs_sub_lt_one_of_mem_unit_Ico (hxa i) (hya i))

end LinftySVP.Geometry
