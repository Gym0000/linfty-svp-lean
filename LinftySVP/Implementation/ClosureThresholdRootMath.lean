import LinftySVP.Search.Terminal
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
import LinftySVP.Algorithm.Constructors.ExpressionsWidths
import LinftySVP.Algorithm.Parameters

namespace LinftySVP.Implementation.ClosureThresholdRoot
open Algorithm

/-- Rational square-root bracket; the upper bound is a power of two so that
the machine performs exactly `2*n` bisections. -/
def Bracket (n width lo hi : ℕ) : Prop :=
  lo < hi ∧ hi ≤ 2^(2*n) ∧ 2^n*(lo*lo) < 9^n ∧
    9^n ≤ 2^n*(hi*hi) ∧ hi ≤ lo+width

theorem bracket_start (n : ℕ) : Bracket n (2^(2*n)) 0 (2^(2*n)) := by
  have ht : 3^n ≤ 2^(2*n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3≤2^2) n
  have hk := rootTest_three_pow n
  unfold rootTest at hk
  unfold Bracket
  refine ⟨(by positivity),le_rfl,by simp,?_,by omega⟩
  simpa only [pow_two] using hk.trans (Nat.mul_le_mul_left (2^n) (Nat.pow_le_pow_left ht 2))

theorem bisect (n width lo hi : ℕ) (h : Bracket n (2*width) lo hi) :
    if 2^n*(((lo+hi)/2)*((lo+hi)/2)) < 9^n then
      Bracket n width ((lo+hi)/2) hi
    else Bracket n width lo ((lo+hi)/2) := by
  obtain ⟨hlt,hq,hlo,hhi,hw⟩:=h
  have hmid : lo≤(lo+hi)/2 ∧ (lo+hi)/2<hi := by omega
  split_ifs with hc
  · exact ⟨hmid.2,hq,hc,hhi,by omega⟩
  · have hs : lo<(lo+hi)/2 := by
      by_contra hn
      have he : (lo+hi)/2=lo := by omega
      rw [he] at hc
      omega
    exact ⟨hs,by omega,hlo,by omega,by omega⟩

theorem bracket_finish (n lo hi : ℕ) (h : Bracket n 1 lo hi) : hi=k n := by
  obtain ⟨hlt,_,hlo,hhi,hw⟩:=h
  have hupper : k n≤hi := Nat.find_min' _ (by simpa [rootTest,pow_two] using hhi)
  have hlower : lo<k n := by
    by_contra hn
    have he : k n≤lo := by omega
    have hs := k_spec n
    have he' := Nat.mul_le_mul_left (2^n) (Nat.pow_le_pow_left he 2)
    simp only [pow_two] at hs he'
    omega
  omega

end LinftySVP.Implementation.ClosureThresholdRoot
