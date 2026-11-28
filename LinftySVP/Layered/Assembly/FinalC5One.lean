import LinftySVP.Layered.Assembly.FinalC5Two
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitDynamicAccessV8

/-! Supplying the install dynamic-access proof (`visitInstallDynamicAccess`) leaves
only the large-branch short phases (`FinalShortPhases`) as parameters for Theorem 1.1. -/
namespace LinftySVP.Layered.Main.Assembly
open Algorithm C5 Impl.ReduceBasis
open MV.Exact UniformPrepared

theorem dynAccessAll : ∀ {m d : ℕ} (p : ℕ) (B : Mat m d) (hp : 257 < p), SlideOracleV2.Admissible B →
    ∀ {j : ℕ} (hj : j < d) (w : Window), (reserveStar.budget p B).fits w →
      VisitInstallDynamicAccess w p B hp hj :=
  fun p B hp ad _ hj w fit => visitInstallDynamicAccess w p B hp ad hj fit

theorem main_of_short (short : FinalShortPhases preparedEndpoint₂) :
    InfinitySVPSpec (programOfC5 Impl.ReduceBasis.reduceBasis) :=
  main_of_two short dynAccessAll

end LinftySVP.Layered.Main.Assembly
