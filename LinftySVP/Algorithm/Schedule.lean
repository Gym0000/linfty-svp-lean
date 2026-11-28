import LinftySVP.Preprocessing.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The fixed width schedule

The depth is the least integer that reaches the width in equation (depth).
All normalized widths are fixed by the dimension before a superlattice is
sampled. These are mathematical definitions; this file does not assert a
machine implementation or a cost bound for computing the schedule.
-/

noncomputable section

namespace LinftySVP.Algorithm

/-- The fixed shortening factor from equation (schedule). -/
def gamma : ℝ := 19 / 20

/-- The dimension-dependent relative error; the zero-dimensional convention is 0. -/
def eta (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 3

/-- `R_j / ell`, defined without any random lattice or scale parameter. -/
def widthRatio (n j : ℕ) : ℝ := (1 + eta n) * gamma⁻¹ ^ j

/-- The actual width at level `j`. -/
def width (n : ℕ) (ell : ℝ) (j : ℕ) : ℝ := widthRatio n j * ell

/-- The normalized target width in equation (depth), using T21's actual factor. -/
def targetRatio (n : ℕ) : ℝ := 8 * (n : ℝ) ^ 5 * Preprocessing.reductionFactor n

theorem gamma_pos : 0 < gamma := by norm_num [gamma]
theorem one_lt_gamma_inv : 1 < gamma⁻¹ := by norm_num [gamma]
theorem gamma_inv_pos : 0 < gamma⁻¹ := inv_pos.mpr gamma_pos

theorem eta_nonneg (n : ℕ) : 0 ≤ eta n := by unfold eta; positivity

theorem eta_le_one (n : ℕ) : eta n ≤ 1 := by
  rcases n with _ | n
  · norm_num [eta]
  · have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact (div_le_one (by positivity : 0 < ((n + 1 : ℕ) : ℝ) ^ 3)).mpr
      (one_le_pow₀ hn)

theorem widthRatio_pos (n j : ℕ) : 0 < widthRatio n j := by
  exact mul_pos (by linarith [eta_nonneg n]) (pow_pos gamma_inv_pos j)

theorem width_pos (n j : ℕ) {ell : ℝ} (hell : 0 < ell) : 0 < width n ell j :=
  mul_pos (widthRatio_pos n j) hell

theorem widthRatio_zero (n : ℕ) : widthRatio n 0 = 1 + eta n := by
  simp [widthRatio]

theorem width_zero (n : ℕ) (ell : ℝ) : width n ell 0 = (1 + eta n) * ell := by
  simp [width, widthRatio]

theorem widthRatio_succ (n j : ℕ) :
    widthRatio n (j + 1) = widthRatio n j * gamma⁻¹ := by
  simp only [widthRatio, pow_succ, mul_assoc]

theorem widthRatio_mono (n : ℕ) : Monotone (widthRatio n) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [widthRatio_succ]
  exact le_mul_of_one_le_right (widthRatio_pos n j).le one_lt_gamma_inv.le

theorem widthRatio_at_least_one (n j : ℕ) : 1 ≤ widthRatio n j := by
  calc
    1 ≤ 1 + eta n := by linarith [eta_nonneg n]
    _ = widthRatio n 0 := (widthRatio_zero n).symm
    _ ≤ widthRatio n j := widthRatio_mono n (Nat.zero_le j)

theorem targetRatio_eq (n : ℕ) :
    targetRatio n = 16 * (n : ℝ) ^ 5 * ((n : ℝ) + 1) := by
  unfold targetRatio Preprocessing.reductionFactor
  ring

theorem targetRatio_le (n : ℕ) : targetRatio n ≤ 16 * ((n : ℝ) + 1) ^ 6 := by
  rw [targetRatio_eq]
  have hpow : (n : ℝ) ^ 5 ≤ ((n : ℝ) + 1) ^ 5 :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 5
  nlinarith

theorem exists_reaching_width (n : ℕ) : ∃ j, targetRatio n ≤ widthRatio n j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (targetRatio n) one_lt_gamma_inv
  refine ⟨j, hj.le.trans ?_⟩
  unfold widthRatio
  have h := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) ≤ 1 + eta n by linarith [eta_nonneg n])
    (pow_nonneg gamma_inv_pos.le j)
  simpa only [one_mul] using h

/-- The least nonnegative level at which the paper's width threshold is reached. -/
def depth (n : ℕ) : ℕ := Nat.find (exists_reaching_width n)

theorem depth_reaches (n : ℕ) : targetRatio n ≤ widthRatio n (depth n) :=
  Nat.find_spec (exists_reaching_width n)

theorem before_depth {n j : ℕ} (hj : j < depth n) : widthRatio n j < targetRatio n :=
  lt_of_not_ge (Nat.find_min (exists_reaching_width n) hj)

theorem depth_le {n j : ℕ} (hj : targetRatio n ≤ widthRatio n j) : depth n ≤ j :=
  Nat.find_min' (exists_reaching_width n) hj

theorem depth_le_iff (n j : ℕ) : depth n ≤ j ↔ targetRatio n ≤ widthRatio n j := by
  constructor
  · intro h
    exact (depth_reaches n).trans (widthRatio_mono n h)
  · exact depth_le

theorem width_depth_reaches (n : ℕ) {ell : ℝ} (hell : 0 ≤ ell) :
    8 * (n : ℝ) ^ 5 * Preprocessing.reductionFactor n * ell ≤
      width n ell (depth n) :=
  mul_le_mul_of_nonneg_right (depth_reaches n) hell

/-- A uniform overshoot bound, also valid in dimension zero. -/
theorem widthRatio_depth_le (n : ℕ) :
    widthRatio n (depth n) ≤ 32 * ((n : ℝ) + 1) ^ 6 := by
  rcases Nat.eq_zero_or_pos (depth n) with ht | ht
  · rw [ht, widthRatio_zero]
    have hp : 1 ≤ ((n : ℝ) + 1) ^ 6 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [eta_le_one n]
  · have hprev := before_depth (n := n) (j := depth n - 1) (by omega)
    have heq : depth n = (depth n - 1) + 1 := by omega
    rw [heq, widthRatio_succ]
    have h := mul_le_mul_of_nonneg_right ((le_of_lt hprev).trans (targetRatio_le n))
      gamma_inv_pos.le
    norm_num [gamma] at h ⊢
    nlinarith [show 0 ≤ ((n : ℝ) + 1) ^ 6 by positivity]

theorem gamma_inv_pow_depth_le (n : ℕ) :
    gamma⁻¹ ^ depth n ≤ 32 * ((n : ℝ) + 1) ^ 6 := by
  calc
    _ ≤ widthRatio n (depth n) := by
      unfold widthRatio
      exact le_mul_of_one_le_left (pow_nonneg gamma_inv_pos.le _)
        (by linarith [eta_nonneg n])
    _ ≤ _ := widthRatio_depth_le n

/-- A polynomial bound for the leaf count of one binary tree. -/
theorem two_pow_depth_le (n : ℕ) :
    (2 : ℝ) ^ depth n ≤ 32 ^ 14 * ((n : ℝ) + 1) ^ 84 := by
  calc
    _ ≤ (gamma⁻¹ ^ 14) ^ depth n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num [gamma]) _
    _ = (gamma⁻¹ ^ depth n) ^ 14 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (32 * ((n : ℝ) + 1) ^ 6) ^ 14 :=
      pow_le_pow_left₀ (pow_nonneg gamma_inv_pos.le _) (gamma_inv_pow_depth_le n) _
    _ = _ := by rw [mul_pow, ← pow_mul]

end LinftySVP.Algorithm
