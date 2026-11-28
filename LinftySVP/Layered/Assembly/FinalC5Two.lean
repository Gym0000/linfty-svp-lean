import LinftySVP.Layered.Impl.ReduceBasis.MVExactFinal
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellBranch
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitExecutionV7
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedReserveWordLaw

namespace LinftySVP.Layered.Main.Assembly
open Algorithm C5 Impl.ReduceBasis
open MV.Exact UniformPrepared

variable (short : FinalShortPhases preparedEndpoint₂)
  (dyn : ∀ {m d : ℕ} (p : ℕ) (B : Mat m d) (hp : 257 < p), SlideOracleV2.Admissible B →
    ∀ {j : ℕ} (hj : j < d) (w : Window), (reserveStar.budget p B).fits w →
      VisitInstallDynamicAccess w p B hp hj)

/-- Instantiate the exact C5 provider with the prepared endpoint and its word law. -/
noncomputable def finalParts : ExactFinalParts where
  R := preparedResources₂
  endpoint := preparedEndpoint₂
  wordLaw := preparedWordLaw₂
  short := short
  branch := fun {m d} p B hp ad {j} hj w fit => visitBranchShell p B hp ad j hj w fit
  numerical := by
    intro m d p B hp ad j hj w fit
    have shell := visitBranchShell p B hp ad j hj w fit
    refine fun _ _ _ => visitNumericalAtReserve preparedWordLaw₂ preparedEndpoint₂ p B hp ad hj w fit
      shell ?_ (dyn p B hp ad hj w fit)
    intro large
    exact short (visitDual B j) large (visit_admissible B ad hj) (visitWork p B j + 7)
      ((visit_work_high p B hp hj.le).trans_le (Nat.le_add_right ..))

include short dyn in
theorem main_of_two : InfinitySVPSpec (programOfC5 Impl.ReduceBasis.reduceBasis) :=
  main_of_final (finalParts short dyn)

end LinftySVP.Layered.Main.Assembly
