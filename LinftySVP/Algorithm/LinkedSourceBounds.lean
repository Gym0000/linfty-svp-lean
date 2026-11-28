import LinftySVP.Algorithm.Procedure
import LinftySVP.Algorithm.Leaf
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Algorithm.Structured
import LinftySVP.Preprocessing.RoundingArithmetic
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Implementation.MachineRepresentation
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
import LinftySVP.Implementation.FractionNormalize
import LinftySVP.Superlattice.StartingWidth
import LinftySVP.Amplification
import LinftySVP.Algorithm.Constructors.ExpressionsWidths
import LinftySVP.WordRAM.CompilerCapacity

/-! Source operands compose along intervals of the same physical program.

The splitting equation below is an actual execution boundary, rather than
an independently supplied description of a returned memory. In particular a
declared fuel upper bound is not treated as an exact return count. Every
prefix and every continuation keeps the same caller program `P`.
-/

noncomputable section

namespace LinftySVP.Algorithm.LinkedBounds

open Structured

/-- Local bounds on exactly the instructions executed during one interval.
There is deliberately no initial-tail field: tails are proved once at the
original physical input, and only writes below the real capacity preserve it. -/
def PrefixBounds (P : Program) (s : State) (steps cells width : ℕ) : Prop :=
  ∀ k < steps, ∀ u ∈ (run P k s).support, u.halted = false →
    ∀ i, P[u.pc]? = some i → WordRAM.Compiler.InstructionBounds cells width u.mem i

theorem instruction_mono {m : Memory} {i : Instr} {cells width cells' width' : ℕ}
    (h : WordRAM.Compiler.InstructionBounds cells width m i)
    (hc : cells ≤ cells') (hw : width ≤ width') :
    WordRAM.Compiler.InstructionBounds cells' width' m i := by
  cases i <;> simp only [WordRAM.Compiler.InstructionBounds] at h ⊢
  all_goals first | omega | trivial

theorem PrefixBounds.mono {P : Program} {s : State} {steps cells width cells' width' : ℕ}
    (h : PrefixBounds P s steps cells width) (hc : cells ≤ cells') (hw : width ≤ width') :
    PrefixBounds P s steps cells' width' := by
  intro k hk u hu hr i hi
  exact instruction_mono (h k hk u hu hr i hi) hc hw

theorem PrefixBounds.restrict {P : Program} {s : State} {steps steps' cells width : ℕ}
    (h : PrefixBounds P s steps cells width) (ht : steps' ≤ steps) :
    PrefixBounds P s steps' cells width := by
  intro k hk
  exact h k (by omega)

/-- A support-wise exact breakpoint suffices; no probabilities are changed
and no continuation of another source program is substituted. -/
theorem PrefixBounds.append {P : Program} {s : State} {first second cells width : ℕ}
    {boundary : PMF State}
    (hrun : run P first s = boundary)
    (ha : PrefixBounds P s first cells width)
    (hb : ∀ t ∈ boundary.support, PrefixBounds P t second cells width) :
    PrefixBounds P s (first + second) cells width := by
  intro k hk u hu hr i hi
  by_cases hfirst : k < first
  · exact ha k hfirst u hu hr i hi
  · have hsplit : k = first + (k - first) := by omega
    rw [hsplit, run_add, hrun] at hu
    obtain ⟨t,ht,hu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hu
    exact hb t ht (k-first) (by omega) u hu hr i hi

/-- Bounds before an actual final halt hold for arbitrarily much remaining
fuel. The halt is fetched once; every subsequent prefix is already halted. -/
theorem PrefixBounds.at_halt (P : Program) (s : State) (steps cells width : ℕ)
    (hh : P[s.pc]? = some .halt) : PrefixBounds P s steps cells width := by
  intro k hk u hu hr i hi
  by_cases hs : s.halted = true
  · rw [run_halted P k s hs] at hu
    have hu := (PMF.mem_support_pure_iff _ _).mp hu
    subst u
    simp [hs] at hr
  · have hs : s.halted = false := Bool.eq_false_iff.mpr hs
    cases k with
    | zero =>
        have hu := (PMF.mem_support_pure_iff _ _).mp hu
        subst u
        have hi : i = .halt := Option.some.inj (hi.symm.trans hh)
        subst i
        trivial
    | succ k =>
        rw [show k+1=1+k by omega,run_add,run_one,
          step_halt P s hs hh,PMF.pure_bind,run_halted _ _ _ rfl] at hu
        have hu := (PMF.mem_support_pure_iff _ _).mp hu
        subst u
        contradiction

/-- Only the physical input tail is added when local same-program intervals
are finally exported to the existing compiler interface. -/
theorem PrefixBounds.sourceBounds {P : Program} {s : State} {steps cells width : ℕ}
    (h : PrefixBounds P s steps cells width)
    (htail : ∀ a, cells ≤ a → s.mem a = 0) :
    WordRAM.Compiler.SourceBounds P (WordRAM.Source.normalize P s) steps cells width :=
  WordRAM.Compiler.SourceBounds.ofAlgorithm P s steps cells width htail h

end LinftySVP.Algorithm.LinkedBounds
