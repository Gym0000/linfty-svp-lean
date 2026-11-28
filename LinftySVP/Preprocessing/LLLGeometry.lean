import LinftySVP.Literature.LLL
import FastersvpLean.GDD26.A4MathSizeReduction
import FastersvpLean.GDD26.A4MathBounds

/-!
# Appendix A: LLLGeometry

Proof adaptation from FasterSVP commit
`d8186b6ad658de94fc5fc63c4c8027f9c1525904`, A4ProgramLLL.lean;
only its pure mathematical proofs, using the weaker
already-published LLLGuarantee, not an extra Lovasz hypothesis.
No original A4Program or unverified implementation module is imported.
These mathematical facts are not machine implementation certificates.
-/

noncomputable section
namespace LinftySVP.Preprocessing

open FasterSVP.GDD26
open InnerProductSpace

theorem lll_squared_chain {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℚ} (hA : Literature.LLLGuarantee A)
    (i j : Fin d) (hij : i ≤ j) :
    ‖gs A i‖ ^ 2 ≤ (2 : ℝ) ^ (j.val - i.val) * ‖gs A j‖ ^ 2 := by
  have hchain (t : ℕ) (hit : i.val ≤ t) (ht : t < d) :
      ‖gs A i‖ ^ 2 ≤ (2 : ℝ) ^ (t - i.val) * ‖gs A ⟨t, ht⟩‖ ^ 2 := by
    induction t, hit using Nat.le_induction with
    | base => simp
    | succ t hit ih =>
      have ht' : t < d := by omega
      calc
        ‖gs A i‖ ^ 2 ≤ (2 : ℝ) ^ (t - i.val) * ‖gs A ⟨t, ht'⟩‖ ^ 2 := ih ht'
        _ ≤ (2 : ℝ) ^ (t - i.val) * (2 * ‖gs A ⟨t + 1, ht⟩‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hA.2 _ _ rfl) (by positivity)
        _ = (2 : ℝ) ^ (t + 1 - i.val) * ‖gs A ⟨t + 1, ht⟩‖ ^ 2 := by
          rw [show t + 1 - i.val = (t - i.val) + 1 by omega, pow_succ]
          ring
  exact hchain j.val hij j.isLt

theorem gs_last_le_integer_combination {m d : ℕ}
    (A : Matrix (Fin m) (Fin (d + 1)) ℚ) (z : Fin (d + 1) → ℤ)
    (hz : z (Fin.last d) ≠ 0) :
    ‖gs A (Fin.last d)‖ ≤ FasterSVP.GDD26.norm (A.mulVec (fun a => (z a : ℚ))) := by
  let v := A.mulVec (fun a => (z a : ℚ))
  have hinner : inner ℝ (toE v) (gs A (Fin.last d)) =
      (z (Fin.last d) : ℝ) * ‖gs A (Fin.last d)‖ ^ 2 := by
    dsimp only [v]
    rw [A4Math.toE_mulVec, sum_inner, Finset.sum_eq_single (Fin.last d)]
    · rw [real_inner_smul_left, A4Math.inner_col_gs_self]
      norm_cast
    · intro a _ ha
      have horth : inner ℝ (gs A (Fin.last d)) (toE (col A a)) = 0 :=
        gramSchmidt_inv_triangular ℝ (fun a => toE (col A a)) (Fin.lt_last_iff_ne_last.mpr ha)
      rw [real_inner_smul_left, real_inner_comm, horth, mul_zero]
    · simp
  have hcs := abs_real_inner_le_norm
    (toE v) (gs A (Fin.last d))
  rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖gs A (Fin.last d)‖), A4Math.norm_toE] at hcs
  have hzabs : (1 : ℝ) ≤ |(z (Fin.last d) : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |z (Fin.last d)| from Int.one_le_abs hz)
  have hsq : ‖gs A (Fin.last d)‖ ^ 2 ≤
      FasterSVP.GDD26.norm v * ‖gs A (Fin.last d)‖ :=
    (le_mul_of_one_le_left (sq_nonneg _) hzabs).trans hcs
  change ‖gs A (Fin.last d)‖ ≤ FasterSVP.GDD26.norm v
  by_cases hgs : gs A (Fin.last d) = 0
  · simpa only [hgs, norm_zero] using (show 0 ≤ FasterSVP.GDD26.norm v from Real.sqrt_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hsq) (norm_pos_iff.mpr hgs)

theorem gs_last_le_independent_radius {m d : ℕ}
    (A : Matrix (Fin m) (Fin (d + 1)) ℚ)
    (v : Fin (d + 1) → Fin m → ℚ)
    (hmem : ∀ a, v a ∈ FasterSVP.GDD26.lattice A) (hli : LinearIndependent ℚ v)
    {r : ℝ} (hr : ∀ a, FasterSVP.GDD26.norm (v a) ≤ r) : ‖gs A (Fin.last d)‖ ≤ r := by
  classical
  choose z hz using hmem
  let Cq : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := fun i j => (z j i : ℚ)
  have hcols : col (A * Cq) = v := by
    funext j i
    exact congrFun (hz j) i
  have hCq : FullColRank Cq := by
    apply LinearIndependent.of_comp A.mulVecLin
    change LinearIndependent ℚ (col (A * Cq))
    rw [hcols]
    exact hli
  have hdet : Cq.det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hCq)
  have hlast : ∃ a, z a (Fin.last d) ≠ 0 := by
    by_contra! hall
    apply (Matrix.linearIndependent_rows_of_det_ne_zero hdet).ne_zero (Fin.last d)
    funext a
    simp [Cq, hall a]
  obtain ⟨a, ha⟩ := hlast
  apply le_trans (gs_last_le_integer_combination A (z a) ha)
  simpa only [hz a] using hr a

theorem lll_gs_le_independent_radius {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℚ} (hA : Literature.LLLGuarantee A)
    (v : Fin d → Fin m → ℚ) (hmem : ∀ a, v a ∈ FasterSVP.GDD26.lattice A)
    (hli : LinearIndependent ℚ v) {r : ℝ} (hr : ∀ a, FasterSVP.GDD26.norm (v a) ≤ r)
    (j : Fin d) : ‖gs A j‖ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := j.isLt; omega : d ≠ 0)
  have hlast := gs_last_le_independent_radius A v hmem hli hr
  have hlast_sq : ‖gs A (Fin.last d)‖ ^ 2 ≤ r ^ 2 := by
    nlinarith [norm_nonneg (gs A (Fin.last d))]
  have hpow : (2 : ℝ) ^ (d - j.val) ≤ (2 : ℝ) ^ (d + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hchain := lll_squared_chain hA j (Fin.last d) (Fin.le_last _)
  have hsq : ‖gs A j‖ ^ 2 ≤ (2 : ℝ) ^ (d + 1) * r ^ 2 := by
    calc
      ‖gs A j‖ ^ 2 ≤ (2 : ℝ) ^ (d - j.val) * ‖gs A (Fin.last d)‖ ^ 2 := hchain
      _ ≤ (2 : ℝ) ^ (d - j.val) * r ^ 2 :=
        mul_le_mul_of_nonneg_left hlast_sq (by positivity)
      _ ≤ (2 : ℝ) ^ (d + 1) * r ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  let p := (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)
  have hp : 0 ≤ p := Real.rpow_nonneg (by norm_num) _
  have hp_sq : p ^ 2 = (2 : ℝ) ^ (d + 1) := by
    dsimp [p]
    rw [← Real.rpow_mul_natCast (by norm_num)]
    simpa using Real.rpow_natCast (2 : ℝ) (d + 1)
  change ‖gs A j‖ ≤ p * r
  nlinarith [mul_nonneg hp ((Real.sqrt_nonneg _).trans (hr 0)), norm_nonneg (gs A j)]

end LinftySVP.Preprocessing
