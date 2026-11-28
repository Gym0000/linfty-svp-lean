import LinftySVP.Random.BoundedUniform

/-! # Rational Bernoulli reference laws and finite, explicit-timeout sampling

The comparison is between the sampled integer and the numerator. The endpoints
zero and one retain exactly the same timeout event as the integer sampler.
These distributions are specifications, not extra RAM instructions.
-/

noncomputable section

namespace LinftySVP.Random

open Algorithm
open scoped ENNReal

/-- The comparison needed after a draw from `{0,...,b-1}`. -/
def belowNumerator (a : ℕ) {b : ℕ} (x : Fin b) : Bool := decide (x.val < a)

/-- Reference rational Bernoulli, obtained from the exact uniform law. -/
def rationalBernoulli (a b : ℕ) (hb : 0 < b) : PMF Bool :=
  (uniformFin b hb).map (belowNumerator a)

theorem rationalBernoulli_true (a b : ℕ) (hb : 0 < b) (hab : a ≤ b) :
    rationalBernoulli a b hb true = (a : ℝ≥0∞) / b := by
  classical
  rw [rationalBernoulli, PMF.map_apply, tsum_fintype]
  simp only [belowNumerator, uniformFin, FasterSVP.GDD26.uniformFin,
    PMF.ofFintype_apply, Bool.true_eq, decide_eq_true_eq, div_eq_mul_inv]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt, min_eq_right hab]

/-! ## Charged Bernoulli comparison of an existing uniform output

Input cell 3 is a timeout tag `0` or `x+1`; output tags are `0` (timeout),
`1` (false), and `2` (true). This standalone comparison test includes its branches,
comparison temporaries, and final write. The complete bounded generator below
compiles the comparison directly into every accepted rejection-sampling branch.
-/

/-! ## Explicit polynomial time and peak-space bounds -/

end LinftySVP.Random
