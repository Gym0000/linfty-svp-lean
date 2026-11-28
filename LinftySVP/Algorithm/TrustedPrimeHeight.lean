import LinftySVP.Implementation.T23ComputedDepthRuntime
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
import LinftySVP.Algorithm.Constructors.ExpressionsWidths
import LinftySVP.Implementation.MatrixParsingResources
import LinftySVP.Literature.LLL
import LinftySVP.Superlattice.Labels
import LinftySVP.WordRAM.CompilerCapacity
import LinftySVP.WordRAM.CompilerProgram
import LinftySVP.Search.PrefixTableCost
import LinftySVP.Search.PrefixTable
import LinftySVP.Literature.BoxPeriodization
import FastersvpLean.GDD26.Problem
import FastersvpLean.GDD26.A4MathBounds
import LinftySVP.Lattice.Shortest
import LinftySVP.Preprocessing.Geometry
import FastersvpLean.GDD26.Hermite
import FastersvpLean.GDD26.PreprocessingLemmas
import FastersvpLean.GDD26.A4MathCompletion
import FastersvpLean.GDD26.A4MathProjection
import LinftySVP.Preprocessing.LLLGeometry
import LinftySVP.Preprocessing.SizeReduction
import LinftySVP.Preprocessing.CompletionEncoding
import LinftySVP.Preprocessing.BasisEncoding
import Mathlib.Data.Rat.Floor
import LinftySVP.Algorithm.Constructors.Expressions

/-! Runtime n -> computed depth -> Q*(n+2)^10 -> h. Only physical n in
cell330 is assumed. The resulting n/h words occupy cells300/301. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace LinftySVP.Algorithm.TrustedPrimeHeight
open Structured Constructors
namespace Depth
end Depth
namespace P
end P
namespace Log
end Log

def product (n : ℕ) : ℕ := Q n*(n+2)^10

end LinftySVP.Algorithm.TrustedPrimeHeight
