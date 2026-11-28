import LinftySVP.Layered.Proofs.C14.Enumeration
import LinftySVP.Layered.Proofs.C5.Cost
import LinftySVP.Literature.GeometryOfNumbers

/-! A dimension-only coefficient box for every lattice point with infinity
norm at most the first reduced column. All projections occur only in proofs. -/

namespace LinftySVP.Layered.Main.C14

open C5 FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing InnerProductSpace
open scoped BigOperators
open private C5.lll_guarantee from LinftySVP.Layered.Proofs.C5.Cost
open private C5.gs_positive C5.gs_real from LinftySVP.Layered.Proofs.C5.Voronoi

private theorem gs_length_pos {n} (A : Mat n n) (rank : FullColRank A) (i : Fin n) :
    0 < ‖gs A i‖ := by
  have h : (0 : ℝ) < (gsSq A i : ℝ) := by exact_mod_cast C5.gs_positive rank i
  rw [C5.gs_real] at h
  nlinarith [norm_nonneg (gs A i)]

private theorem gs_head {n} (A : Mat n n) (hn : 0 < n) :
    gs A ⟨0,hn⟩ = toE (col A ⟨0,hn⟩) := by
  cases n with
  | zero => omega
  | succ d => exact gramSchmidt_bot ℝ _

/-- LLL's consecutive squared-length inequalities control the first column
against each orthogonal direction, even for a very skew input basis. -/
private theorem head_le_height {n} (A : Mat n n) (hn : 0 < n)
    (lllA : Literature.LLLGuarantee A) (i : Fin n) :
    FasterSVP.GDD26.norm (col A ⟨0,hn⟩) ≤ (2 : ℝ)^n * ‖gs A i‖ := by
  let o : Fin n := ⟨0,hn⟩
  have chain := lll_squared_chain lllA o i (show o.val ≤ i.val from Nat.zero_le _)
  have p : (2 : ℝ)^(i.val-o.val) ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
  have one : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have p' : (2 : ℝ)^(i.val-o.val) ≤ ((2 : ℝ)^n)^2 :=
    p.trans (by nlinarith)
  have bound := chain.trans (mul_le_mul_of_nonneg_right p' (sq_nonneg _))
  rw [← mul_pow] at bound
  have out := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp bound
  simpa only [o, gs_head, norm_toE] using out

private noncomputable def projection {n} (A : Mat n n) (i : Fin n) (v : Point n) : ℝ :=
  inner ℝ (toE v) (gs A i) / ‖gs A i‖^2

private theorem projection_bound {n} (A : Mat n n) (hn : 0 < n)
    (rank : FullColRank A) (lllA : Literature.LLLGuarantee A) (i : Fin n)
    (v : Point n) (hr : infNorm v ≤ infNorm (col A ⟨0,hn⟩)) :
    |projection A i v| ≤ (projectionFactor n : ℝ) := by
  have hl := head_le_height A hn lllA i
  have hi := gs_length_pos A rank i
  have dim : Real.sqrt n ≤ (n : ℝ) + 1 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have len : ‖toE v‖ ≤ (projectionFactor n : ℝ) * ‖gs A i‖ := by
    rw [norm_toE]
    calc
      _ ≤ Real.sqrt n * infNorm v := euclideanNorm_le_sqrt_mul_infNorm v
      _ ≤ ((n : ℝ)+1) * ((2:ℝ)^n * ‖gs A i‖) :=
        mul_le_mul dim (hr.trans ((infNorm_le_euclidean _).trans hl)) (infNorm_nonneg _) (by positivity)
      _ = _ := by simp only [projectionFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
                               Nat.cast_one, Nat.cast_ofNat, mul_assoc]
  rw [projection, abs_div, abs_of_nonneg (sq_nonneg ‖gs A i‖)]
  apply (div_le_iff₀ (sq_pos_of_pos hi)).mpr
  calc
    _ ≤ ‖toE v‖ * ‖gs A i‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_right len hi.le).trans_eq (by ring)

private theorem projection_sum {n} (A : Mat n n) (i : Fin n) (z : Coeff n) :
    projection A i (position A z) = ∑ j, (z j : ℝ) * projection A i (col A j) := by
  simp only [projection, position, toE_mulVec, sum_inner, real_inner_smul_left,
    Rat.cast_intCast, Finset.sum_div, mul_div_assoc]

private theorem projection_self {n} (A : Mat n n) (rank : FullColRank A) (i : Fin n) :
    projection A i (col A i) = 1 := by
  rw [projection, inner_col_gs_self, div_self (ne_of_gt (sq_pos_of_pos (gs_length_pos A rank i)))]

private theorem projection_before {n} (A : Mat n n) {i j : Fin n} (hj : j < i) :
    projection A i (col A j) = 0 := by
  have h := gramSchmidt_inv_triangular ℝ (fun l => toE (col A l)) hj
  rw [projection, real_inner_comm, show inner ℝ (gs A i) (toE (col A j)) = 0 from h, zero_div]

private theorem projection_after {n} (A : Mat n n) (reduced : SizeReduced A)
    {i j : Fin n} (hj : i < j) : |projection A i (col A j)| ≤ 1 := by
  have h := reduced i j hj
  rw [projection, abs_div, abs_of_nonneg (sq_nonneg ‖gs A i‖)]
  apply div_le_one_of_le₀ _ (sq_nonneg _)
  linarith [abs_nonneg (inner ℝ (toE (col A j)) (gs A i))]

/-- Back substitution in the unit upper triangular change from lattice
coefficients to normalized orthogonal projections. -/
private theorem coefficient_step {n} (A : Mat n n) (rank : FullColRank A)
    (reduced : SizeReduced A) (z : Coeff n) (i : Fin n) {D M : ℝ} (hM : 0 ≤ M)
    (hi : |projection A i (position A z)| ≤ D)
    (tail : ∀ j, i < j → |(z j : ℝ)| ≤ M) : |(z i : ℝ)| ≤ D + n*M := by
  classical
  let terms (j : Fin n) := (z j : ℝ) * projection A i (col A j)
  let rest := Finset.univ.erase i
  have split : (∑ j ∈ rest, terms j) + (z i : ℝ) = projection A i (position A z) := by
    rw [projection_sum]
    simpa only [rest, terms, projection_self A rank i, mul_one] using
      Finset.sum_erase_add (s := Finset.univ) terms (Finset.mem_univ i)
  have other (j : Fin n) (hj : j ∈ rest) : |terms j| ≤ M := by
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with lt | gt
    · simpa only [terms, projection_before A lt, mul_zero, abs_zero] using hM
    · dsimp only [terms]
      rw [abs_mul]
      exact (mul_le_mul (tail j gt) (projection_after A reduced gt) (abs_nonneg _) hM).trans_eq (mul_one _)
  have rem : |∑ j ∈ rest, terms j| ≤ n*M := calc
    _ ≤ ∑ j ∈ rest, |terms j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ rest, M := Finset.sum_le_sum other
    _ = (rest.card : ℝ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by simp [rest])) hM
  have diag : (z i : ℝ) = projection A i (position A z) - ∑ j ∈ rest, terms j := by linarith
  rw [diag]
  exact (abs_sub _ _).trans (add_le_add hi rem)

/-- Any vector competitive with the first reduced column has a code in
the dimension-only box. The bound applies to the actual LLL output. -/
theorem bounded_coefficients {n} (B : Mat n n) (hn : 0 < n) (rank : FullColRank B)
    (z : Coeff n) (hr : let A := applyChange B (lll B).out
      infNorm (position A z) ≤ infNorm (col A ⟨0,hn⟩)) :
    ∀ i, (z i).natAbs ≤ radius n := by
  let A := applyChange B (lll B).out
  have rankA : FullColRank A := fullColRank_mul_intMatrix B rank _ (lll_unit B)
  have lllA : Literature.LLLGuarantee A := C5.lll_guarantee B rank
  let D : ℝ := projectionFactor n
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have backward (k : ℕ) : ∀ i : Fin n, n ≤ i.val + k →
      |(z i : ℝ)| ≤ D * ((n : ℝ)+1)^k := by
    induction k with
    | zero => intro i hi; have := i.isLt; omega
    | succ k ih =>
      intro i hi
      have tail (j : Fin n) (hj : i < j) : |(z j : ℝ)| ≤ D*((n : ℝ)+1)^k := by
        exact ih j (by change i.val < j.val at hj; omega)
      have one : (1 : ℝ) ≤ ((n : ℝ)+1)^k := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have grow : D ≤ D*((n : ℝ)+1)^k := le_mul_of_one_le_right hd one
      calc
        _ ≤ D + n*(D*((n : ℝ)+1)^k) := coefficient_step A rankA lllA.1 z i
          (mul_nonneg hd (by positivity)) (projection_bound A hn rankA lllA i _ hr) tail
        _ ≤ D*((n : ℝ)+1)^k + n*(D*((n : ℝ)+1)^k) := add_le_add_left grow _
        _ = _ := by rw [pow_succ]; ring
  intro i
  have out : |(z i : ℝ)| ≤ (radius n : ℝ) := by
    simpa only [radius, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, D] using
      backward n i (by omega)
  exact_mod_cast (show ((z i).natAbs : ℝ) ≤ (radius n : ℝ) by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using out)

end LinftySVP.Layered.Main.C14
