import LinftySVP.Random.Bernoulli

/-! # Adaptive coupling on a common history space

The transition kernels may depend on the entire state, including the transcript.
The conditional error bound is needed only when the two preceding histories
agree. No independence among successive failure events is assumed.
-/

noncomputable section

namespace LinftySVP.Random

open scoped ENNReal

/-- Iterate history-dependent kernels. The state may itself be a full transcript. -/
def adaptiveLaw {α : Type*} (kernel : ℕ → α → PMF α) (initial : PMF α) : ℕ → PMF α
  | 0 => initial
  | n + 1 => (adaptiveLaw kernel initial n).bind (kernel n)

/-- The prescribed cap, with a separate no-call case. -/
def randomAttemptBudget (Rrand n : ℕ) : ℕ :=
  if Rrand = 0 then 0 else Nat.clog 2 Rrand + n + 20

@[simp] theorem randomAttemptBudget_zero (n : ℕ) : randomAttemptBudget 0 n = 0 := by
  simp [randomAttemptBudget]

theorem randomAttemptBudget_error (Rrand n : ℕ) :
    (Rrand : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ randomAttemptBudget Rrand n ≤
      ((2 : ℝ≥0∞)⁻¹) ^ (n + 20) := by
  by_cases hz : Rrand = 0
  · simp [hz]
  · have hp : (Rrand : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ Nat.clog 2 Rrand := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) Rrand
    have hinv : (Rrand : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ Nat.clog 2 Rrand ≤ 1 := by
      calc
        _ ≤ (2 : ℝ≥0∞) ^ Nat.clog 2 Rrand * ((2 : ℝ≥0∞)⁻¹) ^ Nat.clog 2 Rrand :=
          mul_le_mul_of_nonneg_right hp (by positivity)
        _ = 1 := by
          rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    simp only [randomAttemptBudget, hz, ↓reduceIte]
    rw [show Nat.clog 2 Rrand + n + 20 = Nat.clog 2 Rrand + (n + 20) by omega,
      pow_add, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq (one_mul _)

end LinftySVP.Random
