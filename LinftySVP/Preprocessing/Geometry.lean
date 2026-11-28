import LinftySVP.Lattice.Basic
import FastersvpLean.GDD26.A4Math

/-!
# Geometric preprocessing and the coordinate radius of a basis cell

This is the analysis interface for T08/T09. It uses the frozen rational column
basis, Euclidean successive minimum and Gram--Schmidt definitions. Existence
below is mathematical existence, with no algorithm or encoding assertion.
No second definition of a fundamental cell is introduced: the radius theorem
applies directly to `realBasis B` and coefficients in `[0,1)`.
-/

noncomputable section

namespace LinftySVP.Preprocessing

open FasterSVP.GDD26
open FasterSVP.GDD26.A4Math

/-- The factor in Lemma 3.1, also defined in dimensions at most three. -/
def reductionFactor (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1)

/-- Only the geometric output of preprocessing, using the existing specification. -/
abbrev Geometry {n : ℕ} (input output : RationalBasis n) : Prop :=
  GeometricPreprocOk input output (reductionFactor n * lambdaN input)

theorem Geometry.det_ne_zero {n : ℕ} {input output : RationalBasis n}
    (h : Geometry input output) (hinput : input.det ≠ 0) : output.det ≠ 0 :=
  det_ne_zero_of_sameLattice h.1 hinput

/-- This includes the small dimensions, but is not a preprocessing program. -/
theorem exists_geometry {n : ℕ} (input : RationalBasis n) (hinput : input.det ≠ 0) :
    ∃ output, Geometry input output := by
  obtain ⟨B, hlat, hgs⟩ := exists_basis_short_gs input hinput
  obtain ⟨C, hsame, hred, hpreserved⟩ := exists_sizeReduced_same_gs B
  refine ⟨C, hsame.trans hlat, hred, fun j => ?_⟩
  rw [hpreserved j]
  apply (hgs j).trans
  have hmin := A4Math.lambdaN_nonneg input
  have hfactor : 1 ≤ reductionFactor n := by
    unfold reductionFactor
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  nlinarith

/-- The finite Pi norm here is the infinity norm; `norm` on the right is Euclidean. -/
theorem infNorm_le_euclidean {n : ℕ} (v : Fin n → ℚ) :
    infNorm v ≤ FasterSVP.GDD26.norm v := by
  apply (infNorm_le_iff (Real.sqrt_nonneg _)).mpr
  intro i
  have h := PiLp.norm_apply_le (toE v) i
  rw [norm_toE] at h
  change ‖(v i : ℝ)‖ ≤ FasterSVP.GDD26.norm v at h
  simpa only [Real.norm_eq_abs, FasterSVP.GDD26.norm] using h

/-- Size reduction turns a uniform GS bound into a coarse column bound. -/
theorem sizeReduced_column_bound {n : ℕ} (B : RationalBasis n)
    (hred : SizeReduced B) {M : ℝ} (hM : 0 ≤ M)
    (hgs : ∀ j, ‖gs B j‖ ≤ M) (j : Fin n) :
    FasterSVP.GDD26.norm (col B j) ≤ n * M := by
  classical
  let s := Finset.univ.filter (fun i : Fin n => i < j)
  have hcard : s.card + 1 ≤ n := by
    have hs : s ⊆ Finset.univ.erase j := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hi).2, Finset.mem_univ i⟩
    have hc := Finset.card_le_card hs
    simp only [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at hc
    have := j.isLt
    omega
  have hcardR : (s.card : ℝ) + 1 ≤ n := by exact_mod_cast hcard
  have hsquares : ∑ i ∈ s, ‖gs B i‖ ^ 2 ≤ (s.card : ℝ) * M ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ s, M ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hgs i) 2
      _ = _ := by simp
  have hcolumn := sizeReduced_length_bound B hred j
  change ‖toE (col B j)‖ ^ 2 ≤ ‖gs B j‖ ^ 2 + (1 / 4 : ℝ) * ∑ i ∈ s, ‖gs B i‖ ^ 2
    at hcolumn
  have hj := pow_le_pow_left₀ (norm_nonneg _) (hgs j) 2
  have hfactor : 1 + (s.card : ℝ) / 4 ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [norm_toE] at hcolumn
  have hnonneg : 0 ≤ (n : ℝ) * M := mul_nonneg (Nat.cast_nonneg n) hM
  nlinarith [Real.sqrt_nonneg (normSq (col B j))]

theorem sizeReduced_column_sum_bound {n : ℕ} (B : RationalBasis n)
    (hred : SizeReduced B) {M : ℝ} (hM : 0 ≤ M) (hgs : ∀ j, ‖gs B j‖ ≤ M) :
    ∑ j, FasterSVP.GDD26.norm (col B j) ≤ (n : ℝ) ^ 2 * M := by
  calc
    _ ≤ ∑ _j : Fin n, (n : ℝ) * M :=
      Finset.sum_le_sum fun j _ => sizeReduced_column_bound B hred hM hgs j
    _ = _ := by simp; ring

/-- The quantity used by the basis check is the sum of column infinity norms. -/
def columnRadius {n : ℕ} (B : RationalBasis n) : ℝ := ∑ j, infNorm (col B j)

theorem columnRadius_nonneg {n : ℕ} (B : RationalBasis n) : 0 ≤ columnRadius B :=
  Finset.sum_nonneg fun j _ => infNorm_nonneg (col B j)

theorem columnRadius_le_euclidean_sum {n : ℕ} (B : RationalBasis n) :
    columnRadius B ≤ ∑ j, FasterSVP.GDD26.norm (col B j) :=
  Finset.sum_le_sum fun j _ => infNorm_le_euclidean (col B j)

/-- A direct bound on the image of the half-open coefficient cube. T05 can
instantiate this with its own fundamental-cell definition. -/
theorem cellPoint_norm_le_columnRadius {n : ℕ} (B : RationalBasis n)
    (c : Fin n → ℝ) (hc : ∀ j, c j ∈ Set.Ico (0 : ℝ) 1) :
    ‖(realBasis B).mulVec c‖ ≤ columnRadius B := by
  apply (pi_norm_le_iff_of_nonneg (columnRadius_nonneg B)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |∑ j, (B i j : ℝ) * c j| ≤ columnRadius B
  calc
    _ ≤ ∑ j, |(B i j : ℝ) * c j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, infNorm (col B j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hc j).1]
      exact (mul_le_mul_of_nonneg_left (hc j).2.le (abs_nonneg _)).trans
        (by simpa only [mul_one, col] using abs_coord_le_infNorm (col B j) i)
    _ = _ := rfl

/-- Equation (cell-radius), without a resource or computability claim. -/
theorem Geometry.columnRadius_bound {n : ℕ} {input output : RationalBasis n}
    (h : Geometry input output) :
    columnRadius output ≤ (n : ℝ) ^ 2 * reductionFactor n * lambdaN input := by
  calc
    _ ≤ ∑ j, FasterSVP.GDD26.norm (col output j) := columnRadius_le_euclidean_sum output
    _ ≤ (n : ℝ) ^ 2 * (reductionFactor n * lambdaN input) :=
      sizeReduced_column_sum_bound output h.2.1
        (mul_nonneg (by unfold reductionFactor; positivity) (A4Math.lambdaN_nonneg input)) h.2.2
    _ = _ := by ring

/-- The Fmax test used by T09, conditional only on its transference conclusion. -/
theorem Geometry.columnRadius_le_Fmax {n : ℕ} {input output : RationalBasis n}
    (h : Geometry input output) {ell : ℝ} (hmin : lambdaN input ≤ 4 * n * ell) :
    columnRadius output ≤ 4 * (n : ℝ) ^ 3 * reductionFactor n * ell := by
  have hmul := mul_le_mul_of_nonneg_left hmin
    (show 0 ≤ (n : ℝ) ^ 2 * reductionFactor n by unfold reductionFactor; positivity)
  calc
    _ ≤ (n : ℝ) ^ 2 * reductionFactor n * lambdaN input := h.columnRadius_bound
    _ ≤ (n : ℝ) ^ 2 * reductionFactor n * (4 * n * ell) := hmul
    _ = _ := by ring

end LinftySVP.Preprocessing
