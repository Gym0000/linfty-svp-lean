import LinftySVP.Algorithm.Schedule
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite parameter computations

The computations below use natural numbers and rational comparisons only.
Their mathematical specifications are related to the unique schedule from
`Schedule`.  These are executable Lean computations, not RAM certificates;
the instruction and representation refinement belongs to T23/T24.
-/

namespace LinftySVP.Algorithm

set_option maxHeartbeats 1000000

/-- Rational comparison used by the finite search for the public depth. -/
def depthTest (n j : ℕ) : Prop :=
  16 * (n : ℚ) ^ 5 * ((n : ℚ) + 1) ≤
    (1 + 1 / (n : ℚ) ^ 3) * (20 / 19 : ℚ) ^ j

instance (n j : ℕ) : Decidable (depthTest n j) := inferInstanceAs (Decidable (_ ≤ _))

theorem depthTest_iff (n j : ℕ) :
    depthTest n j ↔ targetRatio n ≤ widthRatio n j := by
  unfold depthTest
  rw [targetRatio_eq]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  norm_num [widthRatio, eta, gamma]

/-- A simple, effective termination bound, independent of real logarithms. -/
def depthSearchBound (n : ℕ) : ℕ := 304 * (n + 1) ^ 6

theorem depthTest_searchBound (n : ℕ) : depthTest n (depthSearchBound n) := by
  rw [depthTest_iff]
  have hb := one_add_mul_le_pow (a := (1 / 19 : ℝ)) (by norm_num)
    (depthSearchBound n)
  have hb' : 16 * ((n : ℝ) + 1) ^ 6 ≤ gamma⁻¹ ^ depthSearchBound n := by
    norm_num [depthSearchBound, gamma] at hb ⊢
    nlinarith
  exact (targetRatio_le n).trans (hb'.trans (by
    unfold widthRatio
    exact le_mul_of_one_le_left (pow_nonneg gamma_inv_pos.le _)
      (by linarith [eta_nonneg n])))

/-- Least rationally checked reaching level; the existence proof supplies a
finite bound, while the comparison and search are executable. -/
def computedDepth (n : ℕ) : ℕ := Nat.find ⟨depthSearchBound n, depthTest_searchBound n⟩

theorem computedDepth_le_searchBound (n : ℕ) : computedDepth n ≤ depthSearchBound n :=
  Nat.find_min' _ (depthTest_searchBound n)

theorem computedDepth_eq_depth (n : ℕ) : computedDepth n = depth n := by
  apply le_antisymm
  · exact Nat.find_min' _ ((depthTest_iff n _).mpr (depth_reaches n))
  · exact depth_le ((depthTest_iff n _).mp (Nat.find_spec
      (show ∃ j, depthTest n j from ⟨_, depthTest_searchBound n⟩)))

/-- Polynomial node-count allowance of equation (polynomial-parameters). -/
def Q (n : ℕ) : ℕ := 2 ^ (computedDepth n + 2)

/-- The upper binary logarithm is computed by integer division. -/
def h (n : ℕ) : ℕ := Nat.clog 2 (Q n * (n + 2) ^ 10)

/-- Integer comparison for the ceiling of the exponential square root. -/
def rootTest (n k : ℕ) : Prop := 9 ^ n ≤ 2 ^ n * k ^ 2

instance (n k : ℕ) : Decidable (rootTest n k) := inferInstanceAs (Decidable (_ ≤ _))

theorem rootTest_three_pow (n : ℕ) : rootTest n (3 ^ n) := by
  unfold rootTest
  have heq : (3 ^ n) ^ 2 = 9 ^ n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [heq]
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-- The least integer specified in the paper, found using integer comparisons. -/
def k (n : ℕ) : ℕ := Nat.find ⟨3 ^ n, rootTest_three_pow n⟩

theorem k_spec (n : ℕ) : 9 ^ n ≤ 2 ^ n * k n ^ 2 :=
  Nat.find_spec ⟨3 ^ n, rootTest_three_pow n⟩

theorem k_min {n j : ℕ} (hj : j < k n) : 2 ^ n * j ^ 2 < 9 ^ n :=
  lt_of_not_ge (Nat.find_min ⟨3 ^ n, rootTest_three_pow n⟩ hj)

theorem k_le_three_pow (n : ℕ) : k n ≤ 3 ^ n :=
  Nat.find_min' _ (rootTest_three_pow n)

theorem k_pos (n : ℕ) : 0 < k n := by
  have hs := k_spec n
  by_contra hn
  have hz : k n = 0 := by omega
  rw [hz] at hs
  simp at hs

/-- The list intensity parameter, entirely computed in the integers. -/
def N (n : ℕ) : ℕ := 2 ^ (3 * h n) * k n

theorem Q_eq (n : ℕ) : Q n = 2 ^ (depth n + 2) := by
  simp [Q, computedDepth_eq_depth]

theorem Q_pos (n : ℕ) : 0 < Q n := by unfold Q; positivity
theorem Q_ge_four (n : ℕ) : 4 ≤ Q n := by
  rw [Q, pow_add]
  have hp : 1 ≤ 2 ^ computedDepth n := Nat.one_le_pow _ _ (by decide)
  omega
theorem N_pos (n : ℕ) : 0 < N n := Nat.mul_pos (by positivity) (k_pos n)

theorem parameter_le_two_pow_h (n : ℕ) : Q n * (n + 2) ^ 10 ≤ 2 ^ h n :=
  Nat.le_pow_clog (by decide) _

theorem two_pow_h_lt (n : ℕ) : 2 ^ h n < 2 * (Q n * (n + 2) ^ 10) := by
  have hx : 1 < Q n * (n + 2) ^ 10 := by
    have : 1 ≤ (n + 2) ^ 10 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Q_ge_four n]
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hx
  have he : h n = (h n - 1) + 1 := by
    have := Nat.clog_pos (by decide : 1 < 2) hx
    change 0 < h n at this
    omega
  rw [he, pow_succ]
  simpa [h, Nat.pred_eq_sub_one, Nat.mul_comm] using
    (Nat.mul_lt_mul_of_pos_right hp (by decide : 0 < 2))

theorem h_ge_two (n : ℕ) : 2 ≤ h n := by
  have hp := parameter_le_two_pow_h n
  have hb : 4 ≤ Q n * (n + 2) ^ 10 :=
    (Q_ge_four n).trans (Nat.le_mul_of_pos_right _ (by positivity))
  by_contra hh
  have : h n = 0 ∨ h n = 1 := by omega
  rcases this with hh | hh <;> norm_num [hh] at hp <;> omega

/-- An explicit polynomial envelope for `Q`, with the exact public depth. -/
theorem Q_poly_bound (n : ℕ) :
    (Q n : ℝ) ≤ 4 * 32 ^ 14 * ((n : ℝ) + 1) ^ 84 := by
  rw [Q_eq, Nat.cast_pow, pow_add]
  norm_num only [Nat.cast_ofNat, pow_two]
  nlinarith [two_pow_depth_le n]

/-- Integer-size envelope; in particular it does not invoke a real logarithm
in any parameter computation. -/
theorem two_pow_h_poly_bound (n : ℕ) :
    (2 : ℝ) ^ h n ≤ 8 * 32 ^ 14 * ((n : ℝ) + 2) ^ 94 := by
  have hh : (2 : ℝ) ^ h n ≤ 2 * ((Q n : ℝ) * ((n : ℝ) + 2) ^ 10) := by
    exact_mod_cast (two_pow_h_lt n).le
  have hq := Q_poly_bound n
  have hp : ((n : ℝ) + 1) ^ 84 ≤ ((n : ℝ) + 2) ^ 84 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ 2 * ((Q n : ℝ) * ((n : ℝ) + 2) ^ 10) := hh
    _ ≤ 2 * ((4 * 32 ^ 14 * ((n : ℝ) + 2) ^ 84) * ((n : ℝ) + 2) ^ 10) := by
      gcongr
      exact hq.trans (by gcongr)
    _ = _ := by ring

/-- The exponential factor in the two-sided intensity estimate. -/
noncomputable def rootBase : ℝ := 3 / Real.sqrt 2

theorem rootBase_pos : 0 < rootBase := by unfold rootBase; positivity
theorem rootBase_sq : rootBase ^ 2 = 9 / 2 := by
  unfold rootBase
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem two_le_rootBase : 2 ≤ rootBase := by
  have hs := rootBase_sq
  nlinarith [rootBase_pos]

theorem k_lower (n : ℕ) : rootBase ^ n ≤ (k n : ℝ) := by
  have hs : (9 : ℝ) ^ n ≤ 2 ^ n * (k n : ℝ) ^ 2 := by exact_mod_cast k_spec n
  have he : (2 : ℝ) ^ n * (rootBase ^ n) ^ 2 = 9 ^ n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, rootBase_sq, ← mul_pow]
    norm_num
  rw [← he] at hs
  have hs' : (rootBase ^ n) ^ 2 ≤ (k n : ℝ) ^ 2 :=
    le_of_mul_le_mul_left hs (by positivity)
  nlinarith

theorem k_upper (n : ℕ) : (k n : ℝ) < rootBase ^ n + 1 := by
  have hs : (2 : ℝ) ^ n * ((k n - 1 : ℕ) : ℝ) ^ 2 < 9 ^ n := by
    exact_mod_cast k_min (by (have := k_pos n; omega))
  have he : (2 : ℝ) ^ n * (rootBase ^ n) ^ 2 = 9 ^ n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, rootBase_sq, ← mul_pow]
    norm_num
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have heq : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
    rw [Nat.cast_sub (k_pos n), Nat.cast_one]
  rw [heq] at hs
  have hb : 0 ≤ rootBase ^ n := (pow_pos rootBase_pos _).le
  rw [← he] at hs
  have hs' : ((k n : ℝ) - 1) ^ 2 < (rootBase ^ n) ^ 2 :=
    lt_of_mul_lt_mul_left hs hp.le
  nlinarith

theorem N_lower (n : ℕ) : 2 ^ (3 * h n) * rootBase ^ n ≤ (N n : ℝ) := by
  push_cast [N]
  exact mul_le_mul_of_nonneg_left (k_lower n) (by positivity)

theorem N_upper (n : ℕ) : (N n : ℝ) ≤ 2 * (2 ^ (3 * h n) * rootBase ^ n) := by
  have hb : 1 ≤ rootBase ^ n := one_le_pow₀ (by linarith [two_le_rootBase])
  have hk : (k n : ℝ) ≤ 2 * rootBase ^ n := by linarith [k_upper n]
  simpa [N, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 2 ^ (3 * h n))

theorem two_pow_le_k (n : ℕ) : (2 : ℝ) ^ n ≤ (k n : ℝ) :=
  (pow_le_pow_left₀ (by norm_num) two_le_rootBase _).trans (k_lower n)

/-- The rational retention probability, with an explicitly nonzero denominator. -/
def q (n : ℕ) : ℚ := (40 / 19 : ℚ) ^ n / (N n : ℚ)

theorem q_real (n : ℕ) : (q n : ℝ) = (2 / gamma) ^ n / (N n : ℝ) := by
  norm_num [q, gamma]

theorem q_pos (n : ℕ) : 0 < q n := by
  unfold q
  exact div_pos (by positivity) (by exact_mod_cast N_pos n)

theorem q_le_inverse_pow (n : ℕ) :
    (q n : ℝ) ≤ 1 / 2 ^ (3 * h n) := by
  have hb : (40 / 19 : ℝ) ≤ rootBase := by nlinarith [rootBase_sq, rootBase_pos]
  have hk := (pow_le_pow_left₀ (by norm_num) hb n).trans (k_lower n)
  rw [q_real]
  norm_num only [gamma]
  have hkpos : (0 : ℝ) < k n := by exact_mod_cast k_pos n
  simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply (div_le_iff₀ (mul_pos (by positivity) hkpos)).mpr
  simpa [div_mul_eq_mul_div, hkpos.ne'] using hk

theorem q_lt_one (n : ℕ) : q n < 1 := by
  have hh : (1 : ℝ) < 2 ^ (3 * h n) :=
    one_lt_pow₀ (by norm_num) (by have := h_ge_two n; omega)
  have hq : (q n : ℝ) < 1 := (q_le_inverse_pow n).trans_lt
    ((div_lt_one (by positivity)).mpr hh)
  exact_mod_cast hq

/-- The tree error allowance in equation (eps-final). -/
noncomputable def epsilonBudget (n : ℕ) : ℝ :=
  (Q n : ℝ) * (1 / 2 ^ h n + 2 ^ (n + 1) / (N n : ℝ))

theorem epsilonBudget_nonneg (n : ℕ) : 0 ≤ epsilonBudget n := by
  unfold epsilonBudget
  positivity

theorem epsilonBudget_bound (n : ℕ) :
    epsilonBudget n ≤ 1 / ((n : ℝ) + 2) ^ 10 +
      2 / ((Q n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 30) := by
  let A : ℝ := ((n : ℝ) + 2) ^ 10
  let H : ℝ := 2 ^ h n
  let U : ℝ := Q n
  have hA : 0 < A := by dsimp [A]; positivity
  have hU : 0 < U := by dsimp [U]; exact_mod_cast Q_pos n
  have hp : U * A ≤ H := by
    dsimp [U, A, H]
    exact_mod_cast parameter_le_two_pow_h n
  have hN : H ^ 3 * (2 : ℝ) ^ n ≤ (N n : ℝ) := by
    simpa [N, H, ← pow_mul, Nat.mul_comm] using
      mul_le_mul_of_nonneg_left (two_pow_le_k n) (by positivity : (0 : ℝ) ≤ 2 ^ (3 * h n))
  have hfrac : (2 : ℝ) ^ (n + 1) / (N n : ℝ) ≤ 2 / H ^ 3 := by
    apply (div_le_iff₀ (by exact_mod_cast N_pos n)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos (by (dsimp [H]; positivity)) 3)).mpr
    have := mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 2)
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm, div_mul_eq_mul_div] using this
  have hfirst : 1 / H ≤ 1 / (U * A) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hU hA) hp
  have hsecond : 2 / H ^ 3 ≤ 2 / (U * A) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hp 3)
  calc
    epsilonBudget n = U * (1 / H + 2 ^ (n + 1) / (N n : ℝ)) := rfl
    _ ≤ U * (1 / (U * A) + 2 / (U * A) ^ 3) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hfirst (hfrac.trans hsecond)) hU.le
    _ = 1 / ((n : ℝ) + 2) ^ 10 +
        2 / ((Q n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 30) := by
      have heq : U * (1 / (U * A) + 2 / (U * A) ^ 3) =
          1 / A + 2 / (U ^ 2 * A ^ 3) := by
        field_simp [hU.ne', hA.ne']
      simpa [A, U, ← pow_mul] using heq

theorem epsilonBudget_simple_bound (n : ℕ) :
    epsilonBudget n ≤ 3 / ((n : ℝ) + 2) ^ 10 := by
  have hq : (1 : ℝ) ≤ Q n := by exact_mod_cast (Q_ge_four n).trans' (by decide : 1 ≤ 4)
  have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : ((n : ℝ) + 2) ^ 10 ≤ (Q n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 30 := by
    calc
      _ ≤ ((n : ℝ) + 2) ^ 30 := pow_le_pow_right₀ hn (by decide)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq)
  have he := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : (0 : ℝ) < ((n : ℝ) + 2) ^ 10) hp
  calc
    _ ≤ 1 / ((n : ℝ) + 2) ^ 10 + 2 / ((n : ℝ) + 2) ^ 10 :=
      (epsilonBudget_bound n).trans (add_le_add_right he _)
    _ = _ := by ring

/-- The concrete target mass from equation (target-M-lower). -/
noncomputable def targetMassLower (n : ℕ) : ℝ :=
  2 ^ (2 * h n) / (16 * (1 + eta n) ^ (2 * n))

theorem targetMassLower_pos (n : ℕ) : 0 < targetMassLower n := by
  unfold targetMassLower
  have := eta_nonneg n
  positivity

private theorem mass_cancel (E C A L B : ℝ)
    (hE : E ≠ 0) (hC : C ≠ 0) (hA : A ≠ 0) (hL : L ≠ 0) (hB : B ≠ 0) :
    E ^ 2 / (16 * A ^ 2) =
      (E ^ 6 * B * C) * (L / (4 * C * E ^ 4)) * L /
        (4 * B * A ^ 2 * L ^ 2) := by
  field_simp
  ring

/-- Instantiation of the numerical target-mass expression using the actual
root width and the covolume lower bound.  The moment theorem itself is the
responsibility of T13; no target-count or distribution assumption is hidden
in this arithmetic lemma. -/
theorem targetMassLower_le_mass {n : ℕ} {ell D : ℝ} (hell : 0 < ell)
    (hD : ell ^ n / (4 * (9 / 8 : ℝ) ^ n * 2 ^ (4 * h n)) ≤ D) :
    targetMassLower n ≤ (N n : ℝ) ^ 2 * D * ell ^ n /
      (4 * (2 * width n ell 0) ^ (2 * n)) := by
  let E : ℝ := 2 ^ h n
  let C : ℝ := (9 / 8 : ℝ) ^ n
  let A : ℝ := (1 + eta n) ^ n
  let L : ℝ := ell ^ n
  let B : ℝ := (4 : ℝ) ^ n
  have hE : 0 < E := by dsimp [E]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hA : 0 < A := by dsimp [A]; have := eta_nonneg n; positivity
  have hL : 0 < L := pow_pos hell _
  have hB : 0 < B := by dsimp [B]; positivity
  have hD' : L / (4 * C * E ^ 4) ≤ D := by
    simpa [L, C, E, ← pow_mul, Nat.mul_comm] using hD
  have hN' : E ^ 6 * B * C ≤ (N n : ℝ) ^ 2 := by
    have hs := pow_le_pow_left₀ (by positivity [rootBase_pos]) (N_lower n) 2
    have he : (rootBase ^ n) ^ 2 = (4 : ℝ) ^ n * (9 / 8 : ℝ) ^ n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul, rootBase_sq, ← mul_pow]
      norm_num
    rw [mul_pow, he] at hs
    have heE : ((2 : ℝ) ^ (3 * h n)) ^ 2 = E ^ 6 := by
      dsimp [E]
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    rw [heE] at hs
    simpa only [B, C, mul_assoc] using hs
  have hnum : (E ^ 6 * B * C) * (L / (4 * C * E ^ 4)) * L ≤
      (N n : ℝ) ^ 2 * D * L := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hN' hD' (by positivity) (by positivity)) hL.le
  have hden : 0 < 4 * B * A ^ 2 * L ^ 2 := by positivity
  have hr : 4 * (2 * width n ell 0) ^ (2 * n) = 4 * B * A ^ 2 * L ^ 2 := by
    rw [width_zero]
    dsimp [B, A, L]
    rw [show 2 * n = n * 2 by omega, pow_mul]
    simp only [mul_pow]
    have ht : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num
    rw [ht]
    ring
  rw [hr]
  have hmass : targetMassLower n = E ^ 2 / (16 * A ^ 2) := by
    simp only [targetMassLower, E, A, ← pow_mul, Nat.mul_comm]
  rw [hmass]
  calc
    _ = (E ^ 6 * B * C) * (L / (4 * C * E ^ 4)) * L /
        (4 * B * A ^ 2 * L ^ 2) :=
      mass_cancel E C A L B hE.ne' hC.ne' hA.ne' hL.ne' hB.ne'
    _ ≤ _ := div_le_div_of_nonneg_right hnum hden.le

theorem eta_le_inv {n : ℕ} (hn : 1 ≤ n) : eta n ≤ (n : ℝ)⁻¹ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hp : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hnR (by decide : 1 ≤ 3)
  exact (div_le_div_of_nonneg_left (by norm_num) hnpos hp).trans_eq (one_div _)

theorem eta_power_bound {n : ℕ} (hn : 1 ≤ n) : (1 + eta n) ^ (2 * n) ≤ 9 := by
  have hb : (1 + eta n) ^ n ≤ Real.exp 1 :=
    (pow_le_pow_left₀ (by linarith [eta_nonneg n])
      (by linarith [eta_le_inv hn]) n).trans Real.one_add_inv_pow_le_exp
  have hp : (1 + eta n) ^ (2 * n) = ((1 + eta n) ^ n) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hp]
  have hsq := pow_le_pow_left₀ (by positivity [eta_nonneg n]) hb 2
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

theorem N_integer_bound (n : ℕ) : N n ≤ 2 ^ (3 * h n + 2 * n) := by
  unfold N
  calc
    _ ≤ 2 ^ (3 * h n) * 3 ^ n := Nat.mul_le_mul_left _ (k_le_three_pow n)
    _ ≤ 2 ^ (3 * h n) * 4 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) n)
    _ = _ := by
      rw [pow_add]
      congr 1
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]

theorem q_integer_representation (n : ℕ) :
    q n = (40 ^ n : ℕ) / ((19 ^ n * N n : ℕ) : ℚ) := by
  simp only [q, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow]
  ring

theorem q_denominator_pos (n : ℕ) : 0 < 19 ^ n * N n := Nat.mul_pos (by positivity) (N_pos n)

theorem q_numerator_bound (n : ℕ) : 40 ^ n ≤ 2 ^ (6 * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by norm_num : 40 ≤ 2 ^ 6) n

theorem q_denominator_bound (n : ℕ) : 19 ^ n * N n ≤ 2 ^ (3 * h n + 7 * n) := by
  calc
    _ ≤ 2 ^ (5 * n) * 2 ^ (3 * h n + 2 * n) := by
      apply Nat.mul_le_mul _ (N_integer_bound n)
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by norm_num : 19 ≤ 2 ^ 5) n
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- The success lower bound supplied to the eventual target-pair theorem. -/
noncomputable def targetSuccessLower (n : ℕ) : ℝ :=
  Real.exp (-2 * epsilonBudget n) /
    (1 + 1 / Real.sqrt (targetMassLower n)) ^ 2

end LinftySVP.Algorithm
