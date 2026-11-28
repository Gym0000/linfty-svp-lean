import LinftySVP.Search.InternalWork
import LinftySVP.Implementation.FractionNormalize
import LinftySVP.Implementation.MachineRepresentation
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Algorithm.Structured
import LinftySVP.Preprocessing.RoundingArithmetic
import LinftySVP.Algorithm.Leaf
import LinftySVP.Algorithm.Procedure
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Implementation.Arithmetic
import LinftySVP.Preprocessing.MatrixEncoding
import LinftySVP.Preprocessing.NatEncoding
import LinftySVP.Algorithm.TimeCap
import LinftySVP.Algorithm.Specification
import FastersvpLean.GDD26.A4MathCompletion
import LinftySVP.Algorithm.Specification
import LinftySVP.Algorithm.SpaceFromTime
import LinftySVP.Preprocessing.Encoding
import LinftySVP.Literature.Primes
import LinftySVP.Random.Calls
import LinftySVP.Algorithm.Scales
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import LinftySVP.Literature.GeometryOfNumbers
import LinftySVP.Algorithm.StructuredRandom
import LinftySVP.Random.Bernoulli
import LinftySVP.Algorithm.Trial
import LinftySVP.Implementation.QuotientSampling

/-!
# A charged base-p decoder for the nonzero-vector sampler

The modulus/bit-width/attempt count are physical words in cells 224--226.
Cells 240--248 are the physical decoder header.  The sampled positive integer
is copied to cell 244 by two actual instructions.  The existing LeafDecode
loop performs every remainder, division and output store.  A zero tag keeps
the original timeout; it is still decoded, so all paths have the same finite
bound.  No enumeration of field elements or vectors occurs.
-/

noncomputable section
open scoped Classical

namespace LinftySVP.Implementation.NonzeroVectorRuntime
open Algorithm Algorithm.Structured

/-- Digits read by the real loop are precisely the original equivalence. -/
theorem basePVector_coordinate {n p : ℕ} [NeZero p] (a : Fin (p ^ n)) (j : Fin n) :
    basePVectorEquiv n p a j = (LeafDecode.digit p a.val j.val : ZMod p) := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
    simp [basePVectorEquiv, Equiv.piCongrRight, LeafDecode.digit,
      finFunctionFinEquiv, ZMod.finEquiv]
    apply Fin.ext
    rfl

theorem nonzeroVector_coordinate {n p : ℕ} [NeZero p]
    (a : Fin (p ^ n - 1)) (j : Fin n) :
    (nonzeroVectorEquiv n p a).val j =
      (LeafDecode.digit p (a.val + 1) j.val : ZMod p) := by
  change basePVectorEquiv n p ((positiveFinEquiv (p ^ n)) a).val j = _
  exact basePVector_coordinate _ _

end LinftySVP.Implementation.NonzeroVectorRuntime
