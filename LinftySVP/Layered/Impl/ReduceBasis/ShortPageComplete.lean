import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourKernels
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInstallExecution
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCandidates

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open C5

theorem tourKernels_of_relative {s : SlideOracleV2.Interface (@exactMV)}
    (provider : Placements.RelativeProvider₂ s) : TourKernels s :=
  ⟨provider,placedInstallRuns,candidateRuns⟩

theorem tourResources_of_package {s : SlideOracleV2.Interface (@exactMV)} {cells words}
    (physical : Physical s cells words) (poly : ChildPolynomial cells words) : TourResources s :=
  tourResources_of_kernels (tourKernels_of_relative (relativeProvider₂_of_package physical poly))

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
