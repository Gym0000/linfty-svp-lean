import LinftySVP.Layered.Impl.ReduceBasis.MVRankWork
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterBody
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumBody
import LinftySVP.Layered.Impl.ReduceBasis.MVRank
import LinftySVP.Layered.Impl.ReduceBasis.MVMetricRows
import LinftySVP.Layered.Impl.ReduceBasis.MVLedgerPath
import LinftySVP.Layered.Impl.ReduceBasis.MVExactSteps

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel MVTrace

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
open Algorithm Structured Kit C5 ArrayKernel MVTrace

theorem prepared_model {m d} (B : Mat m d) :
    let r := C5.rankFacets d B
    let z := C5.pick B r.out
    C5.svpPrepared B=⟨z.out,r.localOps+z.localOps,[],max r.peak z.peak⟩ := by
  unfold C5.svpPrepared
  simp [Bind.bind,Rank.no_calls,model]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
