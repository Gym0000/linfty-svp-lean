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
import LinftySVP.Search.PrefixRuntimeMath
import LinftySVP.Search.PrefixRuntimeEncoding
import LinftySVP.Superlattice.StartingWidth
import LinftySVP.Implementation.QuotientSampling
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
import LinftySVP.Implementation.GridConstruction
import Mathlib.Algebra.Polynomial.Eval.Degree
import LinftySVP.Amplification
import LinftySVP.Algorithm.LinkedSourceBounds

/-! Keep numeric effective addresses separate from operand widths. Each
exact segment uses the clock of its own supported placed execution. -/
noncomputable section

namespace LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

open Structured

/-- The write target of the actual opcode, including the pointer in a store. -/
def writeTarget (m : Memory) : Instr → Option ℕ
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _
    | .load d _ | .randBit d => some d
  | .store a _ => some (m a).toNat
  | .jmpPos .. | .halt => none

/-- Every active executed opcode writes only inside the given finite domain. -/
def WritePrefix (P : Program) (s : State) (steps : ℕ) (writes : Finset ℕ) : Prop :=
  ∀ k < steps, ∀ u ∈ (run P k s).support, u.halted=false →
    ∀ i, P[u.pc]?=some i → ∀ a, writeTarget u.mem i=some a → a∈writes

private theorem step_outside (P : Program) (s t : State) (a : ℕ)
    (outside : s.halted=false → ∀ i, P[s.pc]?=some i → writeTarget s.mem i≠some a)
    (ht : t ∈ (step P s).support) : t.mem a=s.mem a := by
  by_cases stopped : s.halted=true
  · rw [step_halted P s stopped] at ht
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
    rfl
  have running := Bool.eq_false_iff.mpr stopped
  cases hi : P[s.pc]? with
  | none =>
    simp only [step,FasterSVP.RAM.step,running, Bool.false_eq_true, ite_false, hi] at ht
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
    rfl
  | some i =>
    have safe := outside running i hi
    cases i <;>
      simp only [step,FasterSVP.RAM.step,running,Bool.false_eq_true,ite_false,hi] at ht
    all_goals
      first
      | obtain ⟨bit,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
        simp only [writeTarget,ne_eq,Option.some.injEq] at safe
        simp only [FasterSVP.RAM.State.advance,Finsupp.update_apply,ite_eq_right (Ne.symm safe)]
      | obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
        first | rfl |
          simp only [writeTarget,ne_eq,Option.some.injEq] at safe
          simp only [FasterSVP.RAM.Instr.exec,FasterSVP.RAM.State.advance,Finsupp.update_apply,ite_eq_right (Ne.symm safe)]

theorem WritePrefix.frame {P : Program} {s : State} {steps : ℕ} {writes : Finset ℕ}
    (bounded : WritePrefix P s steps writes) (k : ℕ) (hk : k ≤ steps)
    (u : State) (hu : u ∈ (run P k s).support) : SameOutside writes s.mem u.mem := by
  intro a away
  induction k generalizing u with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hu
    rfl
  | succ k ih =>
    change k+1 ≤ steps at hk
    change u ∈ (run P (k+1) s).support at hu
    rw [run_add] at hu
    obtain ⟨p,hp,hu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hu
    rw [run_one] at hu
    exact (step_outside P p u a (fun live i found hit =>
      away (bounded k (by omega) p hp live i found a hit)) hu).trans (ih (by omega) p hp)

end LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
