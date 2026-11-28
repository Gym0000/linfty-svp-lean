import LinftySVP.Layered.Main.Obligations

/-! Bounds for the number of proposals in the actual leaf loop. -/

noncomputable section

namespace LinftySVP.Layered.Main.LeafProposalBound
open Algorithm Model
open scoped Classical

theorem leaf_width_pos {n : ℕ} {ell : ℚ} (hell : 0 < ell) (j : ℕ) :
    0 < rationalWidth n ell j := by
  unfold rationalWidth rationalEta
  positivity

private theorem leaf_padding {n : ℕ} {ell : ℚ} (he : 0 < ell) :
    2 * (n : ℚ)^2 * fmax n ell ≤ rationalWidth n ell (treeDepth n) := by
  rw [treeDepth_eq, computedDepth_eq_depth]
  have h := width_depth_reaches n (show 0 ≤ (ell : ℝ) by exact_mod_cast he.le)
  rw [← rationalWidth_eq] at h
  change (8 * (n : ℝ)^5 * (2*(n+1))) * (ell : ℝ) ≤ _ at h
  have hq : (16 : ℚ) * n^5 * ((n : ℚ)+1) * ell ≤ rationalWidth n ell (depth n) := by
    have h' : (16 : ℝ) * n^5 * ((n : ℝ)+1) * ell ≤
        (rationalWidth n ell (depth n) : ℝ) := by nlinarith
    exact_mod_cast h'
  calc
    _ = (16 : ℚ) * n^5 * ((n : ℚ)+1) * ell := by rw [fmax_default]; ring
    _ ≤ _ := hq

theorem proposals_le {n : ℕ} (d : GridData n) (hn : 1 ≤ n) (he : 0 < d.ell) :
    ⌈proposals d⌉₊ ≤ 3 * N n := by
  let R := rationalWidth n d.ell (treeDepth n)
  let F := fmax n d.ell
  have hR : 0 < R := leaf_width_pos he _
  have hF : 0 ≤ F := by dsimp [F, fmax, fmaxWith]; positivity
  have hq : proposals d = (N n : ℚ) * (2 * (R + F)) ^ n / (2 * R) ^ n := by
    change (N n : ℚ) * ((R + F) / R) ^ n = _
    rw [mul_div_assoc, ← div_pow, mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]
  rw [hq, ← leafRationalCount, leafRationalCount_eq]
  exact Moments.leafProposalCount_le_three_mul hn (by exact_mod_cast hF) (by exact_mod_cast hR)
    (by exact_mod_cast leaf_padding he)

end LinftySVP.Layered.Main.LeafProposalBound
