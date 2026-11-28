import LinftySVP.Algorithm.Procedure
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Search.InternalWork
import LinftySVP.Implementation.FractionNormalize
import LinftySVP.Implementation.MachineRepresentation
import LinftySVP.Algorithm.Structured
import LinftySVP.Preprocessing.RoundingArithmetic
import LinftySVP.Algorithm.Leaf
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
import LinftySVP.Search.PrefixTableCost
import LinftySVP.Search.PrefixTable

/-! A charged stable binary-radix scatter of complete occurrence records.
This is one sorting pass, not a free sort or a claim that the input is sorted.
The two buckets have separate physical capacity; neither IDs nor side tags
are interpreted, deduplicated, or detached from their labels. -/

noncomputable section
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace LinftySVP.Search.Terminal.Radix
open Algorithm Algorithm.Structured Implementation

structure Record where
  key : ℤ
  id : ℤ
  side : ℤ
  deriving DecidableEq, Repr

def digit (D : ℤ) (x : Record) : ℤ := (x.key / D) % 2
def bucket (D : ℤ) (b : Bool) (xs : List Record) : List Record :=
  xs.filter (fun x => decide (digit D x = if b then 1 else 0))

theorem digit_cases (D : ℤ) (x : Record) : digit D x = 0 ∨ digit D x = 1 := by
  have := Int.emod_nonneg (x.key / D) (by decide : (2 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos (x.key / D) (by decide : (0 : ℤ) < 2)
  unfold digit; omega

/-- Permutation of whole records, with multiplicity, not merely set equality. -/
theorem buckets_perm (D : ℤ) (xs : List Record) :
    (bucket D false xs ++ bucket D true xs).Perm xs := by
  have hn : (fun x : Record => decide (digit D x = 1)) =
      (fun x : Record => !decide (digit D x = 0)) := by
    funext x
    rcases digit_cases D x with h | h <;> simp [h]
  simpa only [bucket, Bool.false_eq_true, ite_false, ite_true, hn] using
    List.filter_append_perm (fun x => decide (digit D x = 0)) xs

theorem buckets_length (D : ℤ) (xs : List Record) :
    (bucket D false xs).length + (bucket D true xs).length = xs.length := by
  simpa only [List.length_append] using (buckets_perm D xs).length_eq


end LinftySVP.Search.Terminal.Radix
