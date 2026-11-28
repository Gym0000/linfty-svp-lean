import LinftySVP.Implementation.NonzeroVectorRuntime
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
import LinftySVP.Superlattice.StartingWidth
import LinftySVP.Amplification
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
import LinftySVP.Preprocessing.RationalGS
import Mathlib.Algebra.Polynomial.Eval.Degree
import LinftySVP.Algorithm.TrustedPrimeHeight
import Mathlib.Data.Rat.Floor
import LinftySVP.Algorithm.Constructors.Expressions
import LinftySVP.Implementation.QuotientSampling
import LinftySVP.Algorithm.TrustedPrimeHeightResources
import Mathlib.LinearAlgebra.Matrix.Block
import LinftySVP.Implementation.ClosureScaleGridMath

/-! Elementary growth bookkeeping for B07's existing explicit prices.
The witnesses are chosen before the entire input family. This file changes
no execution semantics and introduces no bound as an execution assumption. -/
noncomputable section
namespace LinftySVP.Preprocessing.ClosureB07Polynomial
open Algorithm Implementation

def Poly {α : Type*} (X : α → ℕ) (f : α → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ a, f a ≤ C * X a ^ k

namespace Poly
variable {α : Type*} {X : α → ℕ} {f g : α → ℕ}

theorem constant (c : ℕ) : Poly X (fun _ => c) := ⟨c,0,by simp⟩
theorem argument : Poly X X := ⟨1,1,by simp⟩
theorem mono (hg : Poly X g) (h : ∀ a, f a ≤ g a) : Poly X f := by
  obtain ⟨C,k,hg⟩ := hg
  exact ⟨C,k,fun a => (h a).trans (hg a)⟩
theorem add (hX : ∀ a, 1 ≤ X a) (hf : Poly X f) (hg : Poly X g) :
    Poly X (fun a => f a + g a) := by
  obtain ⟨C,k,hf⟩ := hf
  obtain ⟨D,l,hg⟩ := hg
  refine ⟨C+D,max k l,fun a => ?_⟩
  have h₁ := (hf a).trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_right (hX a) (Nat.le_max_left k l)))
  have h₂ := (hg a).trans (Nat.mul_le_mul_left D
    (Nat.pow_le_pow_right (hX a) (Nat.le_max_right k l)))
  simpa only [Nat.add_mul] using Nat.add_le_add h₁ h₂
theorem mul (hf : Poly X f) (hg : Poly X g) : Poly X (fun a => f a * g a) := by
  obtain ⟨C,k,hf⟩ := hf
  obtain ⟨D,l,hg⟩ := hg
  refine ⟨C*D,k+l,fun a => ?_⟩
  simpa only [pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul (hf a) (hg a)
theorem pow (hf : Poly X f) (d : ℕ) : Poly X (fun a => f a ^ d) := by
  obtain ⟨C,k,hf⟩ := hf
  refine ⟨C^d,k*d,fun a => ?_⟩
  simpa only [mul_pow,←pow_mul] using Nat.pow_le_pow_left (hf a) d
theorem maximum (hX : ∀ a, 1 ≤ X a) (hf : Poly X f) (hg : Poly X g) :
    Poly X (fun a => max (f a) (g a)) :=
  (hf.add hX hg).mono (fun _ => max_le (by omega) (by omega))
end Poly

def Exp {α : Type*} (n X : α → ℕ) (f : α → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ a, f a ≤ C * 3 ^ n a * X a ^ k

namespace Exp
variable {α : Type*} {n X : α → ℕ} {f g : α → ℕ}
theorem ofPoly (h : Poly X f) : Exp n X f := by
  obtain ⟨C,k,h⟩ := h
  refine ⟨C,k,fun a => (h a).trans ?_⟩
  have he : 1 ≤ 3 ^ n a := Nat.one_le_pow _ _ (by decide)
  simpa only [Nat.mul_one] using Nat.mul_le_mul_right (X a ^ k) (Nat.mul_le_mul_left C he)
theorem mono (hg : Exp n X g) (h : ∀ a, f a ≤ g a) : Exp n X f := by
  obtain ⟨C,k,hg⟩ := hg
  exact ⟨C,k,fun a => (h a).trans (hg a)⟩
theorem add (hX : ∀ a, 1 ≤ X a) (hf : Exp n X f) (hg : Exp n X g) :
    Exp n X (fun a => f a + g a) := by
  obtain ⟨C,k,hf⟩ := hf
  obtain ⟨D,l,hg⟩ := hg
  refine ⟨C+D,max k l,fun a => ?_⟩
  have h₁ := (hf a).trans (Nat.mul_le_mul_left (C*3^n a)
    (Nat.pow_le_pow_right (hX a) (Nat.le_max_left k l)))
  have h₂ := (hg a).trans (Nat.mul_le_mul_left (D*3^n a)
    (Nat.pow_le_pow_right (hX a) (Nat.le_max_right k l)))
  simpa only [Nat.add_mul] using Nat.add_le_add h₁ h₂
theorem mulPoly (hf : Exp n X f) (hg : Poly X g) :
    Exp n X (fun a => f a * g a) := by
  obtain ⟨C,k,hf⟩ := hf
  obtain ⟨D,l,hg⟩ := hg
  refine ⟨C*D,k+l,fun a => ?_⟩
  simpa only [pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul (hf a) (hg a)
theorem exponential : Exp n X (fun a => 3 ^ n a) := ⟨1,0,by simp⟩
end Exp
end LinftySVP.Preprocessing.ClosureB07Polynomial
