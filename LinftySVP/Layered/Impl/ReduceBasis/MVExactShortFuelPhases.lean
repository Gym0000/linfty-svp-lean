import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelSuffix
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelSweep

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort

theorem shortCalledIn_of_moves (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d)
    (large : 4≤d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child)
    (w : Window) (fit : (shortBudget₂ child D).fits w) (moves : ShortTourMoves D child high w) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    InstallWindow.Safety w (SlideSelectedV2.called (SlideOracleV2.basicProvider basic)) (Known (openingOut l D)) := by
  have old := (shortBudget₂_covers child D).fits fit
  exact calledInOfTours basic D large ad child high w old (shortTourWindows_of_visits basic D large ad child high w old
    (shortVisits_of_threeMoves basic D large ad child high w fit moves))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
