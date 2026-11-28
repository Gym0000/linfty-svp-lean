import LinftySVP.Random.AdaptiveCoupling
import LinftySVP.Algorithm.StructuredRandom
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Implementation.RepresentationBounds

/-!
# The common finite-random-call interface

The request determines the result type, reference law and finite law. All
clients use the same explicit timeout and rejection-attempt budget. These
observations do not add an instruction to the machine. Actual implementations
are fixed returning source procedures, with runtime operands in memory.
-/

noncomputable section

namespace LinftySVP.Random.Calls

open scoped ENNReal

/-- The per-call cap is shared across all consumers, including prime search.
The zero-call case remains zero, without evaluating a logarithm at zero. -/
abbrev attemptBudget := randomAttemptBudget

theorem total_error_le (calls dimension : ℕ) :
    (calls : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ attemptBudget calls dimension ≤
      ((2 : ℝ≥0∞)⁻¹) ^ (dimension + 20) :=
  randomAttemptBudget_error calls dimension

end LinftySVP.Random.Calls
