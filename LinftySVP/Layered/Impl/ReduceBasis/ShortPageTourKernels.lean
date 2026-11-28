import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveExecution
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourBody

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open C5

/-- Obligations below the tour controller. All caller transactions, selected
oracle visits, both move branches, and moveAt's final embed/tidy are supplied
by the consumer. -/
structure TourKernels (s : SlideOracleV2.Interface (@exactMV)) : Prop where
  provider : Placements.RelativeProvider₂ s
  install : PlacedInstallRuns
  candidates : CandidateRuns

theorem tourResources_of_kernels {s : SlideOracleV2.Interface (@exactMV)} (kernels : TourKernels s) :
    TourResources s :=
  tourResources_of_visited (tourBodies_of_moves (moves_of_install kernels.provider kernels.install) kernels.candidates)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
