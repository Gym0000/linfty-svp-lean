import LinftySVP.Layered.Enumeration.Assembly.Conditional
import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Row

/-! # The second theorem: enumerating all ℓ∞ shortest vectors, unconditionally

`allShortestProgram` is one fixed compiled program of the frozen randomized log-cost RAM.
On every valid input basis it halts within C·3ⁿ·poly time and space with a legal output
(a canonical, duplicate-free list of lattice vectors), and with probability at least 2/3
the output is exactly the set of all shortest nonzero vectors in the ℓ∞ norm
(`AllShortestSpec`, Enumeration/Specification.lean).
Physical rows: collect, terminal, basic, amplify, small, dispatch, radix, write;
resources over the main theorem's base (`mainBase`, the obligations of Theorem 1.1). -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

/-- All eight physical rows and the resources contract, over the base of Theorem 1.1. -/
def finalExports : Exports mainBase := exportsOf Impl.Terminal.terminalExport

/-- The enumeration program (n+1 reporting rounds). -/
def allShortestProgram := program finalExports.obligations

/-- **Second theorem** (all ℓ∞ shortest vectors, success ≥ 2/3, C·3ⁿ·poly time and space). -/
theorem allShortest : AllShortestSpec allShortestProgram :=
  allShortest_of_terminal _

theorem allShortest_exists : ∃ P, AllShortestSpec P := ⟨_, allShortest⟩

end LinftySVP.Layered.Enumeration

#print axioms LinftySVP.Layered.Enumeration.allShortest
