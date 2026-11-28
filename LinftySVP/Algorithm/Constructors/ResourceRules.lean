import LinftySVP.Algorithm.Procedure
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Implementation.RepresentationBounds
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
import LinftySVP.WordRAM.CompilerIO

/-! Source obligations from phase-indexed invariants. Effective dense addresses
are separate from sparse peak and from the widths needed to price a load. -/

noncomputable section

namespace LinftySVP.Algorithm.Constructors.Resources
open Structured

/-- Physical source endpoints and local backend operand widths are metadata,
separate from both charged time and the sparse memory measure. -/
structure Envelope where
  cells : ℕ
  width : ℕ

theorem instruction_mono (m : Memory) (i : Instr) {cells L cells' L' : ℕ}
    (hc : cells ≤ cells') (hw : L ≤ L')
    (hi : WordRAM.Compiler.InstructionBounds cells L m i) :
    WordRAM.Compiler.InstructionBounds cells' L' m i := by
  cases i <;> simp only [WordRAM.Compiler.InstructionBounds] at hi ⊢ <;> omega

end LinftySVP.Algorithm.Constructors.Resources
