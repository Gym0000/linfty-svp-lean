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
import LinftySVP.Search.TerminalRadix
import LinftySVP.Search.TerminalRadixSortMath
import LinftySVP.Search.Terminal
import LinftySVP.Superlattice.StartingWidth
import LinftySVP.Algorithm.Constructors.ExpressionsWidths
import LinftySVP.Search.PrefixTableCost
import LinftySVP.Search.PrefixTable
import LinftySVP.Preprocessing.RationalGS
import LinftySVP.Algorithm.Constructors.ExpressionsWidths
import LinftySVP.Search.PrefixTableCost
import LinftySVP.Search.PrefixTable
import LinftySVP.Preprocessing.RationalGS
import LinftySVP.Search.Terminal
import LinftySVP.Superlattice.Labels
import LinftySVP.Superlattice.StartingWidth
import LinftySVP.Amplification
import LinftySVP.Search.PrefixRuntimeMath
import LinftySVP.Search.PrefixRuntimeEncoding
import LinftySVP.Algorithm.Constructors.Expressions
import Mathlib.Data.Finsupp.Interval
import LinftySVP.Search.TerminalOriginalDirectoryOrder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Floor
import LinftySVP.Implementation.T23ComputedDepthRuntime
import LinftySVP.Preprocessing.ClosureB07Polynomial
import LinftySVP.Implementation.NonzeroVectorRuntime
import LinftySVP.Implementation.MatrixParsingResources
import LinftySVP.Literature.LLL
import LinftySVP.WordRAM.CompilerCapacity
import LinftySVP.WordRAM.CompilerProgram
import LinftySVP.Implementation.ClosureThresholdFormulas
import LinftySVP.Implementation.PacketParsing
import LinftySVP.Superlattice.Construction
import LinftySVP.Implementation.MatrixParsing
import LinftySVP.Literature.BoxPeriodization
import FastersvpLean.GDD26.Problem
import FastersvpLean.GDD26.A4MathBounds
import LinftySVP.Lattice.Shortest
import LinftySVP.Preprocessing.Geometry
import FastersvpLean.GDD26.Hermite
import FastersvpLean.GDD26.PreprocessingLemmas
import FastersvpLean.GDD26.A4MathProjection
import LinftySVP.Preprocessing.LLLGeometry
import LinftySVP.Preprocessing.SizeReduction
import LinftySVP.Preprocessing.CompletionEncoding
import LinftySVP.Preprocessing.BasisEncoding
import LinftySVP.Implementation.GridConstruction
import Mathlib.Algebra.Polynomial.Eval.Degree
import LinftySVP.Algorithm.TrustedPrimeHeight
import LinftySVP.Implementation.QuotientSampling
import LinftySVP.Algorithm.TrustedPrimeHeightResources
import Mathlib.LinearAlgebra.Matrix.Block
import LinftySVP.Implementation.ClosureScaleGridMath
import LinftySVP.Moments.Basic
import LinftySVP.Random.AdaptiveCoupling
import Mathlib.Data.List.OfFn
import LinftySVP.Implementation.T23ComputedDepthRuntime
import LinftySVP.Preprocessing.ClosureB07Polynomial
import LinftySVP.Implementation.NonzeroVectorRuntime
import LinftySVP.Implementation.MatrixParsingResources
import LinftySVP.Literature.LLL
import LinftySVP.WordRAM.CompilerCapacity
import LinftySVP.WordRAM.CompilerProgram
import LinftySVP.Implementation.ClosureThresholdFormulas
import LinftySVP.Implementation.PacketParsing
import LinftySVP.Superlattice.Construction
import LinftySVP.Implementation.MatrixParsing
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
import LinftySVP.Implementation.GridConstruction
import Mathlib.Algebra.Polynomial.Eval.Degree
import LinftySVP.Algorithm.TrustedPrimeHeight
import Mathlib.Data.Rat.Floor
import LinftySVP.Implementation.QuotientSampling
import LinftySVP.Algorithm.TrustedPrimeHeightResources
import Mathlib.LinearAlgebra.Matrix.Block
import LinftySVP.Implementation.ClosureScaleGridMath
import Mathlib.FieldTheory.Finite.Basic
import LinftySVP.Moments.Basic
import LinftySVP.Random.AdaptiveCoupling

/-! A carried incumbent's description width depends on the original
lattice and on its nonincreasing infinity norm. The two-word encoding has
linear bit width in the actual number of tagged input words. -/
noncomputable section
set_option Elab.async false
namespace LinftySVP.Algorithm.W06ScaleIterationWidth
open Structured Constructors Implementation Preprocessing Search FasterSVP.GDD26
variable {n : ℕ} (B : RationalBasis n) (hv : ValidInput B) (v : Fin n→ℚ)
local notation "S" => inputSize B
local notation "first" => Trial.firstColumn B (And.left hv)

theorem first_norm : infNorm first ≤ (2:ℝ)^S := by
  apply (infNorm_le_iff (by positivity)).mpr
  intro i
  exact (Preprocessing.abs_entry_lt_two_pow_size B i ⟨0,by have:=hv.1;omega⟩).le

theorem scalar (member : v ∈ lattice B) (h : infNorm v ≤ infNorm first) (i : Fin n) :
    (encRat (v i)).length ≤ 6*S+7 := by
  have hm := (abs_coord_le_infNorm v i).trans (h.trans (first_norm B hv))
  have hd := Encoding.denLcm_size_le B
  have hh := encRat_length_le_of_abs_le_pow (v i) (denLcm B) S (denLcm_pos B)
    (entry_den_dvd_of_mem_lattice B member i) hm
  change (denLcm B).size ≤ S+1 at hd
  omega

theorem length (member : v ∈ lattice B) (h : infNorm v ≤ infNorm first) :
    (encVec v).length ≤ n*(6*S+7) := by
  rw [length_encVec]
  calc
    _ ≤ ∑ _i : Fin n,(6*S+7) := Finset.sum_le_sum (fun i _=>scalar B hv v member h i)
    _ = _ := by simp

end LinftySVP.Algorithm.W06ScaleIterationWidth
