import LinftySVP.Geometry.SeparatedSupport

/-! # Scaling and packing for positively separated sets

This file turns the unit-scale finite cube estimate into the corresponding
estimate at an arbitrary positive separation scale. The set is an arbitrary
real-coordinate set; lattice structure is intentionally not assumed here.
-/

noncomputable section

open scoped BigOperators

namespace LinftySVP.Geometry

theorem tent_scale {lam R x : ℝ} (hlam : 0 < lam) :
    tent R (lam * x) = lam * tent (R / lam) x := by
  rw [tent, tent, abs_mul, abs_of_pos hlam]
  rw [mul_max_of_nonneg _ _ hlam.le]
  congr 1
  · field_simp
  · ring

theorem prod_tent_scale {n : ℕ} {lam R : ℝ} (hlam : 0 < lam) (x : Fin n → ℝ) :
    (∏ i, tent R (lam * x i)) = lam ^ n * ∏ i, tent (R / lam) (x i) := by
  simp_rw [tent_scale hlam]
  rw [Finset.prod_mul_distrib]
  simp

private theorem cubeSeparated_scale_subtype {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {s : Set (Fin n → ℝ)} (hs : CubeSeparatedAt lam s) (P : Finset s) :
    CubeSeparated (P.image (fun x i => x.1 i / lam)) := by
  intro x hx y hy hne
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  have hne₀ : x₀.1 ≠ y₀.1 := by
    intro h
    apply hne
    funext i
    rw [h]
  obtain ⟨i, hi⟩ := hs x₀.property y₀.property hne₀
  refine ⟨i, ?_⟩
  change 1 ≤ |x₀.1 i / lam - y₀.1 i / lam|
  rw [← sub_div, abs_div, abs_of_pos hlam]
  simpa using (le_div_iff₀ hlam).mpr (by simpa using hi)

private theorem scale_preimage_injective {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {s : Set (Fin n → ℝ)} :
    Function.Injective (fun x : s => fun i => x.1 i / lam) := by
  intro x y hxy
  apply Subtype.ext
  funext i
  have hxy' := congrFun hxy i
  change x.1 i / lam = y.1 i / lam at hxy'
  exact (div_left_inj' hlam.ne').mp hxy'

/-- The positive-scale packing estimate for an arbitrary separated set. -/
theorem separated_tent_sum_le {n : ℕ} {lam R : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    {s : Set (Fin n → ℝ)} (hs : CubeSeparatedAt lam s) :
    ∑' x : s, ∏ i, tent R (x.1 i) ≤ lam ^ n * tentMass (R / lam) ^ n := by
  classical
  let K : Finset s := (hs.finite_support_prod_tent hlam R).toFinset
  let Q : Finset (Fin n → ℝ) := K.image (fun x i => x.1 i / lam)
  have hQ : CubeSeparated Q := by
    exact cubeSeparated_scale_subtype hlam hs K
  have hsum :
      (∑ x ∈ K, ∏ i, tent R (x.1 i)) =
        ∑ y ∈ Q, ∏ i, tent R (lam * y i) := by
    dsimp [Q]
    let g : s → (Fin n → ℝ) := fun x i => x.1 i / lam
    have hginj : Set.InjOn g K := by
      intro x hx y hy hxy
      exact scale_preimage_injective hlam hxy
    rw [Finset.sum_image hginj]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [g]
    apply Finset.prod_congr rfl
    intro i hi
    have hxi : lam * (x.1 i / lam) = x.1 i := by field_simp
    rw [hxi]
  calc
    (∑' x : s, ∏ i, tent R (x.1 i)) =
        ∑ x ∈ K, ∏ i, tent R (x.1 i) := by
      exact hs.tsum_prod_tent_eq_sum hlam R
    _ = ∑ y ∈ Q, ∏ i, tent R (lam * y i) := hsum
    _ = lam ^ n * ∑ y ∈ Q, ∏ i, tent (R / lam) (y i) := by
      simp_rw [prod_tent_scale hlam]
      rw [Finset.mul_sum]
    _ ≤ lam ^ n * tentMass (R / lam) ^ n := by
      gcongr
      exact cube_tent_sum_le Q (by positivity) hQ

/-- Under `R ≥ 8lam/9`, the scale-free form retains the exact `9/8` constant. -/
theorem separated_tent_sum_le_nine_eighths {n : ℕ} {lam R : ℝ}
    (hlam : 0 < lam) (hR : 8 * lam / 9 ≤ R)
    {s : Set (Fin n → ℝ)} (hs : CubeSeparatedAt lam s) :
    ∑' x : s, ∏ i, tent R (x.1 i) ≤
      (9 / 8 : ℝ) ^ n * R ^ (2 * n) / lam ^ n := by
  have hR0 : 0 ≤ R := by nlinarith
  have hratio : 8 / 9 ≤ R / lam := by
    rw [le_div_iff₀ hlam]
    nlinarith
  have hmain := separated_tent_sum_le hlam hR0 hs
  have hmass := tentMass_le_nine_eighths hratio
  calc
    (∑' x : s, ∏ i, tent R (x.1 i)) ≤ lam ^ n * tentMass (R / lam) ^ n := hmain
    _ ≤ lam ^ n * ((9 / 8 : ℝ) * (R / lam) ^ 2) ^ n := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (tentMass_nonneg _) hmass n)
        (pow_nonneg hlam.le n)
    _ = (9 / 8 : ℝ) ^ n * R ^ (2 * n) / lam ^ n := by
      have hlam0 : lam ≠ 0 := ne_of_gt hlam
      simp only [mul_pow, div_pow]
      rw [← pow_mul, ← pow_mul]
      rw [show 2 * n = n + n by omega, pow_add]
      field_simp [hlam0]
      ring

end LinftySVP.Geometry
