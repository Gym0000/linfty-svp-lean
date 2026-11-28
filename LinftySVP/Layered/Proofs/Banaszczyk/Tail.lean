import LinftySVP.Layered.Proofs.Banaszczyk.Gaussian
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian tails for the endpoint of Ban93 (2.1)

The cutoff parameter `u` is squared radius per dimension, in units of the
Gaussian width. Lemma (1.5)'s comparison of two widths suffices at just two
cutoffs. The shifted upper bound uses positivity of the Gaussian Fourier
coefficients, as in (1.2) and (1.4).
-/

noncomputable section

namespace LinftySVP.Layered.Proofs.Banaszczyk

variable {n : ℕ}

def tailTerm (B : RationalBasis n) (s : ℝ) (x : Fin n → ℝ) (u : ℝ) (z : Fin n → ℤ) : ℝ :=
  if u * n ≤ (radius B x z / s) ^ 2 then term B s x z else 0

def tail (B : RationalBasis n) (s : ℝ) (x : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑' z, tailTerm B s x u z

/-- Ban93 (1.2), absolute convergence of the real character sum. -/
theorem summable_phased (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (x : Fin n → ℝ) : Summable (fun z => term B s 0 z * phase x z) := by
  apply (summable_term B hB hs 0).of_norm_bounded
  intro z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ term B s 0 z from (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (show 0 ≤ term B s 0 z from (Real.exp_pos _).le)
    (abs_phase_le_one x z)

/-- Ban93 (1.1) at the origin. -/
theorem mass_origin_dual (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s) :
    mass B s 0 = (s ^ n / covolume B) * mass (Analysis.dualBasis B) s⁻¹ 0 := by
  simpa [mass, phase_zero_shift] using gaussian_poisson B hB hs 0 (fun _ => ⟨le_rfl, zero_lt_one⟩)

/-- Ban93 (1.2), the centered mass dominates the mass of a translate. -/
theorem mass_le_origin (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1) : mass B s x ≤ mass B s 0 := by
  rw [gaussian_poisson B hB hs x hx, mass_origin_dual B hB hs]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (pow_nonneg hs.le _) (covolume_nonneg _))
  apply (summable_phased _ (Analysis.dualBasis_det_ne_zero hB) (inv_pos.mpr hs) x).tsum_le_tsum
    _ (summable_term _ (Analysis.dualBasis_det_ne_zero hB) (inv_pos.mpr hs) 0)
  intro z
  exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.mp (abs_phase_le_one x z)).2

/-- Ban93 (1.4)(i), growth of centered mass under dilation of the width. -/
theorem mass_dilate (B : RationalBasis n) (hB : B.det ≠ 0) {s a : ℝ} (hs : 0 < s) (ha : 1 ≤ a) :
    mass B (a * s) 0 ≤ a ^ n * mass B s 0 := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hD := Analysis.dualBasis_det_ne_zero hB
  have hm : mass (Analysis.dualBasis B) (a * s)⁻¹ 0 ≤ mass (Analysis.dualBasis B) s⁻¹ 0 := by
    apply (summable_term _ hD (by positivity) 0).tsum_le_tsum _ (summable_term _ hD (by positivity) 0)
    intro z
    unfold term weight
    simp only [div_inv_eq_mul]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
    apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hs.le)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs.le ha) (norm_nonneg _)
  rw [mass_origin_dual B hB (mul_pos ha' hs), mass_origin_dual B hB hs, mul_pow]
  calc
    _ ≤ (a ^ n * s ^ n / covolume B) * mass (Analysis.dualBasis B) s⁻¹ 0 :=
      mul_le_mul_of_nonneg_left hm (by positivity [covolume_pos hB])
    _ = _ := by ring

/-- Ban93 (1.5), convergence of the masked tail, including its boundary. -/
theorem summable_tailTerm (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (x : Fin n → ℝ) (u : ℝ) : Summable (tailTerm B s x u) := by
  apply Summable.of_nonneg_of_le _ _ (summable_term B hB hs x)
  · intro z
    unfold tailTerm
    split_ifs <;> first | exact (Real.exp_pos _).le | exact le_rfl
  · intro z
    unfold tailTerm
    split_ifs <;> first | exact le_rfl | exact (Real.exp_pos _).le

/-- Ban93 (1.5), fixed-dilation version of the tail estimate. -/
theorem gaussian_tail (B : RationalBasis n) (hB : B.det ≠ 0) {s a : ℝ} (hs : 0 < s)
    (ha : 1 ≤ a) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1) (u : ℝ) :
    tail B s x u ≤ (a * Real.exp (-Real.pi * u * (1 - a⁻¹ ^ 2))) ^ n * mass B s 0 := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  let c := Real.exp (-Real.pi * u * (1 - a⁻¹ ^ 2))
  have hc : 0 ≤ c ^ n := pow_nonneg (Real.exp_pos _).le n
  have hcut : 0 ≤ 1 - a⁻¹ ^ 2 := by
    have hi := (inv_le_one₀ ha').mpr ha
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1 + a⁻¹ by positivity)]
  have hpt (z) : tailTerm B s x u z ≤ c ^ n * term B (a * s) x z := by
    unfold tailTerm
    split_ifs with hz
    · unfold term weight c
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have heq : radius B x z / (a * s) = (radius B x z / s) * a⁻¹ := by ring
      rw [heq, mul_pow]
      linarith only [mul_nonneg (mul_nonneg Real.pi_pos.le hcut) (sub_nonneg.mpr hz)]
    · exact mul_nonneg hc (Real.exp_pos _).le
  have hsum := (summable_tailTerm B hB hs x u).tsum_le_tsum hpt
    ((summable_term B hB (mul_pos ha' hs) x).mul_left (c ^ n))
  rw [tsum_mul_left] at hsum
  calc
    tail B s x u ≤ c ^ n * mass B (a * s) x := hsum
    _ ≤ c ^ n * (a ^ n * mass B s 0) := mul_le_mul_of_nonneg_left
      ((mass_le_origin B hB (mul_pos ha' hs) x hx).trans (mass_dilate B hB hs ha)) hc
    _ = _ := by rw [mul_pow]; ring

/-- Ban93 (2.2), inequality (16) with only the zero frequency below the dual cutoff. -/
theorem mass_deficit (B : RationalBasis n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1)
    (hgap : ∀ k ≠ 0, (3 / 4 : ℝ) * n ≤ (radius (Analysis.dualBasis B) 0 k / s⁻¹) ^ 2) :
    mass B s 0 - mass B s x ≤ (s ^ n / covolume B) * (2 * tail (Analysis.dualBasis B) s⁻¹ 0 (3/4)) := by
  let D := Analysis.dualBasis B
  have hD := Analysis.dualBasis_det_ne_zero hB
  have ha := summable_term D hD (inv_pos.mpr hs) 0
  have hb := summable_phased D hD (inv_pos.mpr hs) x
  have hpt (k) : term D s⁻¹ 0 k - term D s⁻¹ 0 k * phase x k ≤ 2 * tailTerm D s⁻¹ 0 (3/4) k := by
    by_cases hk : k = 0
    · subst k
      simp only [phase_zero_frequency, mul_one, sub_self]
      unfold tailTerm
      split_ifs <;> simp
    · simp only [tailTerm, ite_eq_left (hgap k hk), D]
      have hp := (abs_le.mp (abs_phase_le_one x k)).1
      have ht : 0 ≤ term (Analysis.dualBasis B) s⁻¹ 0 k := (Real.exp_pos _).le
      nlinarith [mul_nonneg ht (show 0 ≤ phase x k + 1 by linarith)]
  have hsum := (ha.sub hb).tsum_le_tsum hpt ((summable_tailTerm D hD (inv_pos.mpr hs) 0 (3/4)).mul_left 2)
  rw [ha.tsum_sub hb, tsum_mul_left] at hsum
  rw [mass_origin_dual B hB hs, gaussian_poisson B hB hs x hx, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hsum (div_nonneg (pow_nonneg hs.le _) (covolume_nonneg _))

/-- Ban93 (1.5) applied with dilations 2 and 4/3. The strict budget holds already in rank two. -/
theorem two_tail_budget (hn : 2 ≤ n) :
    2 * (2 * Real.exp (-Real.pi * (3/4) * (1 - (2 : ℝ)⁻¹ ^ 2))) ^ n +
      ((4/3) * Real.exp (-Real.pi * (1/3) * (1 - (4/3 : ℝ)⁻¹ ^ 2))) ^ n < 1 := by
  have hd₁ := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7/4) 7
  have hp₁ := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5/11) 4
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hd₁ hp₁
  have hd₂ := Real.exp_le_exp.mpr (show (7/4 : ℝ) ≤ 9 * Real.pi / 16 by linarith [Real.pi_gt_d2])
  have hp₂ := Real.exp_le_exp.mpr (show (5/11 : ℝ) ≤ 7 * Real.pi / 48 by linarith [Real.pi_gt_d2])
  have hd : 2 * Real.exp (-Real.pi * (3/4) * (1 - (2 : ℝ)⁻¹ ^ 2)) ≤ 7/20 := by
    rw [show -Real.pi * (3/4) * (1 - (2 : ℝ)⁻¹ ^ 2) = -(9 * Real.pi / 16) by ring,
      Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith
  have hp : (4/3) * Real.exp (-Real.pi * (1/3) * (1 - (4/3 : ℝ)⁻¹ ^ 2)) ≤ 17/20 := by
    rw [show -Real.pi * (1/3) * (1 - (4/3 : ℝ)⁻¹ ^ 2) = -(7 * Real.pi / 48) by ring,
      Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith
  have hd₃ := (pow_le_pow_left₀ (by positivity) hd n).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  have hp₃ := (pow_le_pow_left₀ (by positivity) hp n).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  linarith only [hd₃, hp₃]

end LinftySVP.Layered.Proofs.Banaszczyk
