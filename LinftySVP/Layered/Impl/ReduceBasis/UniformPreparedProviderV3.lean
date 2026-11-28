import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerLoopV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRepsV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankStride
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedChildV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInWalk
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInFrom
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumCVP
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInLoop

/-! Uniform prepared provider for arbitrary bases, changes, caller frames
and saved histories; the basic and exact consumers share its resource family. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV

noncomputable def layerBounds : RankStepBounds where
  steps := fun {m d} p B i =>
    let q := i.val+1
    let C := Rank.subbasis B q i.isLt
    let P := Rank.prefixResult B i.val i.isLt.le
    let n := 2^q
    let st := Layers.initial C n P.localOps P.peak
    1+Layers.repeatSteps C P.out p (2*d) (Rank.savedAt p m d) (Rank.workAt p m d) n (layerFuel C) st
  words := fun {m d} B i =>
    let q := i.val+1
    let C := Rank.subbasis B q i.isLt
    let P := Rank.prefixResult B i.val i.isLt.le
    Layers.repeatWords C P.out (layerFuel C) (Layers.initial C (2^q) P.localOps P.peak)

noncomputable def preparedSteps {m d} (t : ℕ) (C : Mat m d) : ℕ :=
  if d=0 then zeroSteps m else 5+(layerBounds.ofLayers.ofRepresentatives.rankSteps t C+(basisMeterSteps C+finalPickSteps t C))

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
