import LinftySVP.Search.PrefixTable

/-!
# Returning runtime coordinate passes

The wrapper below exposes the fixed coordinate-pass source through one
runtime ABI, without baking its input layout or alphabet into the executable.
Its proof witnesses describe the contents of physical arrays. They are used
only in proofs: neither execution nor instruction text uses classical choice.
-/

noncomputable section

namespace LinftySVP.Search.PrefixRuntimeScheduler

open Algorithm Algorithm.Structured
open Algorithm.Structured.Returning

/-- A whole strided coordinate pass computes the exact inclusive row sum.
This equation covers every alphabet digit, including the zero digit. -/
theorem coordinate_row (s stride : ℕ) (f : ℕ → ℕ) (k b : ℕ)
    (hd : 0 < stride) (hb : b < stride) (hk : k < s) :
    RuntimePrefix.coordinateValue s stride f (k * stride + b) =
      ∑ j ∈ Finset.range (k + 1), f (j * stride + b) := by
  have hdigit (j : ℕ) (hj : j < s) : ((j * stride + b) / stride) % s = j := by
    rw [Nat.mul_comm j stride, Nat.mul_add_div hd, Nat.div_eq_of_lt hb, Nat.add_zero]
    exact Nat.mod_eq_of_lt hj
  induction k with
  | zero =>
    have hz : (b / stride) % s = 0 := by rw [Nat.div_eq_of_lt hb]; simp
    rw [show 0 * stride + b = b by omega, RuntimePrefix.coordinateValue]
    simp [hz]
  | succ k ih =>
    rw [RuntimePrefix.coordinateValue]
    have hcond : 0 < stride ∧ 0 < ((k + 1) * stride + b) / stride % s := by
      rw [hdigit (k + 1) hk]
      exact ⟨hd, by omega⟩
    rw [dite_eq_left hcond]
    have hsub : (k + 1) * stride + b - stride = k * stride + b := by
      rw [Nat.add_mul]; omega
    rw [hsub, ih (by omega), Finset.sum_range_succ (n := k + 1)]
    omega

/-- Materialized successive suffix-prefix arrays. Layer zero is the actual
histogram; each following layer is written by the fixed coordinate pass. -/
def layerValues (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | j + 1 => RuntimePrefix.coordinateValue s (s ^ j) (layerValues s f j)

end LinftySVP.Search.PrefixRuntimeScheduler
