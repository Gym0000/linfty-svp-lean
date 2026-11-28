import LinftySVP.Algorithm.TrustedPrimeHeight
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
import LinftySVP.Implementation.QuotientSampling

/-! All fees of the same height producer are polynomial in its original
dimension and the bit width of its enclosing code placement. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace LinftySVP.Algorithm.TrustedPrimeHeight
open Structured Constructors
open Implementation (addressBits_mul_le addressBits_pow_le)

def argument (n limit : ℕ) := n+addressBits limit+1
def width (n limit : ℕ) := 100000*(argument n limit)^6

-- The common bound simultaneously covers all generated products and depth operands.
theorem widths (n limit : ℕ) :
    depthSearchBound n ≤ width n limit ∧ computedDepth n+2 ≤ width n limit ∧
    addressBits n ≤ width n limit ∧ addressBits (computedDepth n+2) ≤ width n limit ∧
    addressBits 2 ≤ width n limit ∧ addressBits 1 ≤ width n limit ∧
    addressBits 10 ≤ width n limit ∧ addressBits (n+2) ≤ width n limit ∧
    addressBits (Q n) ≤ width n limit ∧ addressBits (product n) ≤ width n limit ∧
    addressBits (h n) ≤ width n limit ∧ addressBits limit ≤ width n limit ∧
    Implementation.T23ComputedDepth.placedWidth n n limit ≤ width n limit := by
  let z := argument n limit
  have hz : 1≤z := by dsimp [z,argument];omega
  have hzp : z≤z^6 := by simpa using Nat.pow_le_pow_right hz (by decide : 1≤6)
  have hn : n≤z^6 := by dsimp [z,argument] at *;omega
  have hl : addressBits limit≤z^6 := by dsimp [z,argument] at *;omega
  have hd : depthSearchBound n≤304*z^6 := by
    unfold depthSearchBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [z,argument];omega) 6)
  have hc := computedDepth_le_searchBound n
  have hbn : addressBits n≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hbc : addressBits (computedDepth n+2)≤computedDepth n+2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hbn2 : addressBits (n+2)≤n+2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hq : addressBits (Q n)≤2*(computedDepth n+2)+1 := by
    have hh:=addressBits_pow_le 2 (computedDepth n+2)
    simpa [Q,show addressBits 2=2 by decide,mul_comm] using hh
  have hp : addressBits (product n)≤2*(computedDepth n+2)+10*(n+2)+2 := by
    have hh:=addressBits_mul_le (Q n) ((n+2)^10)
    have hb:=(addressBits_pow_le (n+2) 10).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hbn2) 1)
    change addressBits (Q n*(n+2)^10)≤_
    omega
  have hh : addressBits (h n)≤addressBits (product n) := by
    have hs : addressBits (h n)≤h n := Nat.size_le.mpr Nat.lt_two_pow_self
    have hc : h n≤addressBits (product n) := by
      change Nat.clog 2 (product n)≤addressBits (product n)
      exact Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.size_le.mp le_rfl))
    omega
  have hpw : Implementation.T23ComputedDepth.placedWidth n n limit ≤ 100000*z^6 := by
    unfold Implementation.T23ComputedDepth.placedWidth Implementation.T23ComputedDepth.valueWidth
    nlinarith
  change depthSearchBound n≤100000*z^6 ∧ computedDepth n+2≤100000*z^6 ∧
    addressBits n≤100000*z^6 ∧ addressBits (computedDepth n+2)≤100000*z^6 ∧
    addressBits 2≤100000*z^6 ∧ addressBits 1≤100000*z^6 ∧
    addressBits 10≤100000*z^6 ∧ addressBits (n+2)≤100000*z^6 ∧
    addressBits (Q n)≤100000*z^6 ∧ addressBits (product n)≤100000*z^6 ∧
    addressBits (h n)≤100000*z^6 ∧ addressBits limit≤100000*z^6 ∧ _
  norm_num only [show addressBits 2=2 by decide,show addressBits 1=1 by decide,
    show addressBits 10=4 by decide]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hpw⟩
  all_goals omega

theorem h_bound (n : ℕ) : h n≤100000*(n+1)^6 := by
  have hp:=(widths n 0).2.2.2.2.2.2.2.2.2.1
  have hh : h n≤addressBits (product n) :=
    by
      change Nat.clog 2 (product n)≤addressBits (product n)
      exact Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.size_le.mp le_rfl))
  simpa [width,argument,show addressBits 0=0 by decide] using hh.trans hp

end LinftySVP.Algorithm.TrustedPrimeHeight
