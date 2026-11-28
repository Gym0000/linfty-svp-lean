import LinftySVP.Layered.Assembly.FinalC5One
import LinftySVP.Layered.Assembly.FinalObligations
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFinalPhases

/-! # Theorem 1.1 of the paper, unconditionally

`programOfC5 reduceBasis` is one fixed compiled program of the frozen randomized
log-cost RAM model. It satisfies the frozen specification `InfinitySVPSpec`
(ℓ∞-SVP: on every execution of a valid input it halts within C·3ⁿ·poly time and
space with a legal output, and outputs a shortest nonzero vector with probability
at least 2/3). -/

namespace LinftySVP.Layered.Main.Assembly
open Algorithm C5 Impl.ReduceBasis
open MV.Exact UniformPrepared

/-- **Theorem 1.1** for the concrete compiled program. -/
theorem theorem_1_1 : InfinitySVPSpec (programOfC5 Impl.ReduceBasis.reduceBasis) :=
  main_of_short finalShortPhases

theorem theorem_1_1_exists : ∃ P, InfinitySVPSpec P :=
  ⟨_, theorem_1_1⟩

#print axioms theorem_1_1
#print axioms theorem_1_1_exists

end LinftySVP.Layered.Main.Assembly
