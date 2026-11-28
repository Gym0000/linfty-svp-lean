import LinftySVP.Implementation.GridConstruction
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
import LinftySVP.Algorithm.Constructors.ExpressionsWidths

/-! Exact integer form of T19's first reaching level. No new schedule or
real-valued comparison is used by the executable producer. -/

namespace LinftySVP.Implementation.T23ComputedDepth
open Algorithm

def left (n j : ℕ) : ℕ := 16*n^8*(n+1)*19^j
def right (n j : ℕ) : ℕ := (n^3+1)*20^j

theorem test_iff (n j : ℕ) (hn : 0<n) : depthTest n j ↔ left n j≤right n j := by
  have he : (1+1/(n:ℚ)^3)*(20/19:ℚ)^j=
      (((n:ℚ)^3+1)*20^j)/((n:ℚ)^3*19^j) := by
    rw [div_pow]
    field_simp
  unfold depthTest
  rw [he,le_div_iff₀ (by positivity)]
  have hl : 16*(n:ℚ)^5*((n:ℚ)+1)*((n:ℚ)^3*19^j)=(left n j:ℚ) := by
    simp only [left,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  rw [hl]
  exact_mod_cast (Iff.rfl : left n j≤right n j ↔ left n j≤right n j)

theorem reaches_iff (n j : ℕ) (hn : 0<n) : computedDepth n≤j ↔ left n j≤right n j := by
  rw [computedDepth_eq_depth,depth_le_iff,←depthTest_iff]
  exact test_iff n j hn

theorem before_iff (n j : ℕ) (hn : 0<n) : j<computedDepth n ↔ right n j<left n j := by
  have hh := reaches_iff n j hn
  omega

theorem left_succ (n j : ℕ) : left n (j+1)=left n j*19 := by
  simp [left,pow_succ,mul_assoc]
theorem right_succ (n j : ℕ) : right n (j+1)=right n j*20 := by
  simp [right,pow_succ,mul_assoc]

def valueWidth (n B : ℕ) : ℕ := 100+10*B+5*(depthSearchBound n+1)

theorem power_bits (a : ℤ) (B j : ℕ) (ha : bits a≤B) : bits (a^j)≤1+j*B := by
  induction j with
  | zero => simp [bits,FasterSVP.RAM.bits]
  | succ j ih =>
    rw [pow_succ]
    have hh := Random.bits_mul_le (a^j) a
    nlinarith

theorem value_width (n B j : ℕ) (hn : bits (n:ℤ)≤B) (hj : j≤computedDepth n) :
    bits (left n j:ℤ)≤valueWidth n B ∧ bits (right n j:ℤ)≤valueWidth n B := by
  have hn8 := power_bits (n:ℤ) B 8 hn
  have hn1 := Random.bits_add_le (n:ℤ) 1 (hn.trans (by omega):bits (n:ℤ)≤B+1)
    (by change 1≤B+1; omega)
  have hn31 := Random.bits_add_le ((n:ℤ)^3) 1 (power_bits (n:ℤ) B 3 hn) (by change 1≤1+3*B; omega)
  have h19 := power_bits 19 5 j (by decide)
  have h20 := power_bits 20 5 j (by decide)
  have h₁ := Random.bits_mul_le (16:ℤ) ((n:ℤ)^8)
  have h₂ := Random.bits_mul_le (16*(n:ℤ)^8) ((n:ℤ)+1)
  have h₃ := Random.bits_mul_le (16*(n:ℤ)^8*((n:ℤ)+1)) ((19:ℤ)^j)
  have h₄ := Random.bits_mul_le ((n:ℤ)^3+1) ((20:ℤ)^j)
  have hj' := hj.trans (computedDepth_le_searchBound n)
  rw [show bits (16:ℤ)=5 by decide] at h₁
  simp only [left,right,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  unfold valueWidth
  constructor <;> nlinarith

theorem depth_width (n B : ℕ) : bits (computedDepth n:ℤ)≤valueWidth n B := by
  have hh := Nat.size_le_size (computedDepth_le_searchBound n)
  have hs : (depthSearchBound n).size≤depthSearchBound n := Nat.size_le.mpr Nat.lt_two_pow_self
  change (computedDepth n).size≤_
  unfold valueWidth
  omega

end LinftySVP.Implementation.T23ComputedDepth
