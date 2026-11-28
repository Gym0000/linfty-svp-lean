import FastersvpLean.GDD26.Problem

/-! # Basic objects for rational ℓ∞-SVP

The ordinary finite Pi norm is the sup norm. Euclidean preprocessing uses the
separate `FasterSVP.GDD26.norm` and must not be substituted for `infNorm` below.
No existence, probability or complexity theorem is assumed in this module.
-/

noncomputable section

namespace LinftySVP

abbrev RationalBasis (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

abbrev lattice {n : ℕ} (B : RationalBasis n) : Set (Fin n → ℚ) :=
  FasterSVP.GDD26.lattice B

/-- The ℓ∞ norm of rational coordinates, valued in ℝ. -/
def infNorm {n : ℕ} (v : Fin n → ℚ) : ℝ := ‖v‖

@[simp] theorem infNorm_zero (n : ℕ) : infNorm (0 : Fin n → ℚ) = 0 := by
  simp [infNorm]

theorem infNorm_nonneg {n : ℕ} (v : Fin n → ℚ) : 0 ≤ infNorm v :=
  norm_nonneg v

@[simp] theorem infNorm_neg {n : ℕ} (v : Fin n → ℚ) : infNorm (-v) = infNorm v := by
  simp [infNorm]

/-- The finite Pi norm is exactly the maximum of the coordinate absolute values.
The nonnegativity hypothesis also covers the zero-dimensional case. -/
theorem infNorm_le_iff {n : ℕ} {v : Fin n → ℚ} {R : ℝ} (hR : 0 ≤ R) :
    infNorm v ≤ R ↔ ∀ i, |(v i : ℝ)| ≤ R := by
  simpa only [infNorm, ← Rat.norm_cast_real, Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg hR : ‖v‖ ≤ R ↔ ∀ i, ‖v i‖ ≤ R)

theorem abs_coord_le_infNorm {n : ℕ} (v : Fin n → ℚ) (i : Fin n) :
    |(v i : ℝ)| ≤ infNorm v :=
  (infNorm_le_iff (infNorm_nonneg v)).mp le_rfl i

theorem infNorm_lt_iff {n : ℕ} {v : Fin n → ℚ} {R : ℝ} (hR : 0 < R) :
    infNorm v < R ↔ ∀ i, |(v i : ℝ)| < R := by
  simpa only [infNorm, ← Rat.norm_cast_real, Real.norm_eq_abs] using
    (pi_norm_lt_iff hR : ‖v‖ < R ↔ ∀ i, ‖v i‖ < R)

@[simp] theorem infNorm_eq_zero_iff {n : ℕ} (v : Fin n → ℚ) :
    infNorm v = 0 ↔ v = 0 :=
  norm_eq_zero

/-- Exact optimality in the infinity norm, including nonzero lattice membership. -/
def IsShortestInfinity {n : ℕ} (B : RationalBasis n) (v : Fin n → ℚ) : Prop :=
  v ∈ lattice B ∧ v ≠ 0 ∧
    ∀ u ∈ lattice B, u ≠ 0 → infNorm v ≤ infNorm u

/-- Half-open box `[-R,R)^n`. -/
def cube {n : ℕ} (R : ℚ) : Set (Fin n → ℚ) :=
  {x | ∀ i, -R ≤ x i ∧ x i < R}

/-- Half-open midpoint box `[-R/2,R/2)^n`. -/
def midpointCube {n : ℕ} (R : ℚ) : Set (Fin n → ℚ) :=
  cube (n := n) (R / 2)

@[simp] theorem mem_cube {n : ℕ} {R : ℚ} {x : Fin n → ℚ} :
    x ∈ cube R ↔ ∀ i, -R ≤ x i ∧ x i < R := Iff.rfl

@[simp] theorem mem_midpointCube {n : ℕ} {R : ℚ} {x : Fin n → ℚ} :
    x ∈ midpointCube R ↔ ∀ i, -(R / 2) ≤ x i ∧ x i < R / 2 := Iff.rfl

/-- Every coordinate difference in one half-open midpoint box is strictly less
than its full width. -/
theorem abs_sub_lt_of_mem_midpointCube {n : ℕ} {R : ℚ} {x y : Fin n → ℚ}
    (hx : x ∈ midpointCube R) (hy : y ∈ midpointCube R) (i : Fin n) :
    |x i - y i| < R := by
  apply abs_lt.mpr
  constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

theorem infNorm_sub_lt_of_mem_midpointCube {n : ℕ} {R : ℚ}
    {x y : Fin n → ℚ} (hR : 0 < R)
    (hx : x ∈ midpointCube R) (hy : y ∈ midpointCube R) :
    infNorm (x - y) < (R : ℝ) := by
  apply (infNorm_lt_iff (by exact_mod_cast hR)).mpr
  intro i
  exact_mod_cast (abs_sub_lt_of_mem_midpointCube hx hy i)

end LinftySVP
