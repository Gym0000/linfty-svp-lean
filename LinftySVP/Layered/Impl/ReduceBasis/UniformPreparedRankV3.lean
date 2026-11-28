import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankLayerV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankCapture

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

noncomputable def RankStepBounds.ofRepresentatives (F : RankStepBounds) : RankStepBounds where
  steps := fun {m d} p B i =>
    let C := Rank.subbasis B (i.val+1) i.isLt
    let P := Rank.prefixResult B i.val i.isLt.le
    let L := C5.representatives C P.out
    let A := C5.filterFacets C L.out
    (6+F.steps p B i)+(filterSteps C L.out (P.localOps+L.localOps) (max P.peak L.peak)+rankCopySteps A.out.length (i.val+1))
  words := fun {m d} B i =>
    let C := Rank.subbasis B (i.val+1) i.isLt
    let P := Rank.prefixResult B i.val i.isLt.le
    let L := C5.representatives C P.out
    max (F.words B i) (max (filterWords C L.out (P.localOps+L.localOps) (max P.peak L.peak))
      (rankCopyWords (C5.filterFacets C L.out).out))

theorem rankStepsOfRepresentatives (F : RankStepBounds) (reps : F.Representatives) : F.ofRepresentatives.Valid := by
  intro m d p B hp i w fit v entry
  let r := i.val
  have more : r<d := i.isLt
  let C := Rank.subbasis B (r+1) more
  let P := Rank.prefixResult B r more.le
  let L := C5.representatives C P.out
  let A := C5.filterFacets C L.out
  let billed :=  P.localOps+L.localOps
  let peak := max P.peak L.peak
  let sv := Rank.savedAt p m d
  let tb := Rank.workAt p m d
  let cp := Layer.scratch tb m (r+1) (2^(r+1))
  let a := cp+L.out.length*(r+1)
  let T := Rank.limit p m d
  let X := F.ofRepresentatives.words B i+addressBits T+2
  have top : T≤w.hi := fit.1
  have wide : X≤(w.env 0).width := fit.2
  have W : X=max (F.words B i) (max (filterWords C L.out billed peak) (rankCopyWords A.out))+T.size+2 := rfl
  obtain ⟨aw,costR,costF⟩ :
      T.size≤X ∧ F.words B i+T.size+2≤X ∧ filterWords C L.out billed peak+T.size≤X := by omega
  obtain ⟨e,k,layer,lf,targetE⟩ := rankLayerRun F reps B i hp w ⟨top,costR.trans wide⟩ v entry
  obtain ⟨e',ref,_,src,arenaE,paid,saveE,remainE,_⟩ := Rank.layer_path entry.1 more _ _ entry.2.2
  obtain rfl : e=e' := ref.memory layer
  obtain ⟨f,j,filter,jf,ef,q,low,endPos,outP,outN,pack,_⟩ := filterAtRank B more hp billed peak
    w ⟨top,costF.trans wide⟩ e ⟨src,arenaE,paid⟩
  have early : sv≤tb := Nat.le_add_right ..
  have tc : tb≤cp := by dsimp [cp,Layer.scratch]; omega
  have ca : cp≤a := Nat.le_add_right ..
  have high : 257<sv := by dsimp [sv,Rank.savedAt]; omega
  have wr (j : R) (free : j.val∉Filter.mutable) := ef j.val (Finset.notMem_union.mpr ⟨free,fun hit => by
    have lo := (Finset.mem_Ico.mp hit).1; change a≤j.val at lo; have := j.isLt; omega⟩)
  have litF : Literals f := ⟨(wr 44 (by decide)).trans src.lit.1,(wr 45 (by decide)).trans src.lit.2.1,
    (wr 46 (by decide)).trans src.lit.2.2⟩
  have size : A.out.length≤2*(2^(r+1)) := (Filter.filter_size C L.out).trans (Nat.mul_le_mul_left _ (Rank.representatives_size C P.out))
  have pc : 2^(r+1)≤(2:ℕ)^d := Nat.pow_le_pow_right (by decide) more
  have sp : sv+A.out.length*(r+1)≤tb := Nat.add_le_add_left (Nat.mul_le_mul (size.trans (Nat.mul_le_mul_left _ pc)) more) _
  have full : Filter.endAt a (r+1) (2*L.out.length)≤T := (Rank.heap_bounds more (Rank.representatives_size C P.out)).2
  have pitch := (rankRoom (m:=m) hp (by omega : 0<d)).2.2.1
  obtain ⟨u,l,copy,kf,tr⟩ := rankCaptureRun A.out high (sp.trans (tc.trans (ca.trans low))) (endPos.trans full)
    (by omega : r+1≤T) (by omega : d-r≤T) aw (by omega) w top wide f pack outP ((wr Rank.saved (by decide)).trans saveE)
    outN ((wr rank (by decide)).trans src.basis.columns) litF ((wr Rank.remaining (by decide)).trans remainE)
    ((wr target (by decide)).trans targetE)
  have combo := appendSteps (xs:=Rank.beginParts++[block Rank.filterSetup])
    (ys:=[Filter.body,block Rank.capture,Rank.copyBody,op (dec Rank.remaining)]) layer (filter.seq copy)
  refine ⟨_,_,combo,?_,tr⟩
  change j≤filterSteps C L.out billed peak at jf
  change k+(j+l)≤(6+F.steps p B i)+(filterSteps C L.out billed peak+rankCopySteps A.out.length (r+1))
  omega

noncomputable def resourcesOfRepresentatives (F : RankStepBounds) : UniformPreparedResources :=
  let N := F.ofRepresentatives
  resources (fun t C => 5+(N.rankSteps t C+(basisMeterSteps C+finalPickSteps t C)))
    (fun C => max (N.maxWords C) (max (basisMeterWords C) (finalPickWords C)))

theorem endpointOfRepresentatives (F : RankStepBounds) (reps : F.Representatives) :
    UniformPreparedSpec.Endpoint (resourcesOfRepresentatives F) :=
  endpointOfRankSteps _ (rankStepsOfRepresentatives F reps)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
