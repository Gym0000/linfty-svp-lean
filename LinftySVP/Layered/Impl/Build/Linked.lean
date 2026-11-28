import LinftySVP.Layered.Impl.Build.Push
import LinftySVP.Layered.Impl.Build.Transitions
import LinftySVP.Layered.Impl.Build.CallCeiling
import LinftySVP.Layered.Impl.Build.WriteCoordinate
import LinftySVP.Layered.Impl.Build.Quotient
import LinftySVP.Layered.Impl.Build.Row

/-! The positive-depth controller uses the phase-bearing frame. Only the
right-vector calculation remains in its arithmetic contract. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open scoped Classical
open private same_result from LinftySVP.Layered.Impl.Build.ActivePage
open private qroom from LinftySVP.Layered.Impl.Build.Frame
open private Controller.push from LinftySVP.Layered.Impl.Build.Controller

private theorem active_action {x : Ctx} {σ m} (fr : ActiveFrame x σ m) :
    ∃ u k, Steps x.w treeAction m u k ∧ k ≤ unit x ∧ SameOutside (footprint x.w) m u ∧ ActiveFrame x σ u ∧
      u 5 = (if σ.top = .leaf then 1 else 0) ∧ u 6 = (if σ.top = .fresh then 1 else 0) := by
  obtain ⟨u,k,run,le,ext,_,a,b⟩ := action_frame fr.toFrame
  obtain ⟨p,small,_,_⟩ := action_path fr.valid fr.status
  have eqn := same_result run p
  exact ⟨u,k,run,le,ext,eqn.symm ▸ fr.bank (small.mono (by decide)),a,b⟩

private theorem active_offset {x : Ctx} {σ m} (fr : ActiveFrame x σ m) (top : σ.top = .fresh) :
    ∃ u k, Steps x.w offsetPrepare m u k ∧ k ≤ unit x ∧ SameOutside (footprint x.w) m u ∧
      ActiveFrame x σ u ∧ StagedAt x.w x.child x.payload (shiftReq x).payload u := by
  obtain ⟨u,k,path,paid,ext,_,st⟩ := prepare_offset fr.toFrame top
  have live := fr.valid.depth
  have raw := prepare_path fr.call (by omega) fr.request.low fr.request.before
  simp only [siteWords,top] at raw
  obtain ⟨a,run,_,keep,stage⟩ := raw (qroom _ trivial) (shift_available x σ fr.valid).2
  have strong := fr.keep keep (stage.base.trans fr.call.base.symm) (stage.brkReg.trans fr.call.brkReg.symm)
    (stage.top.trans fr.call.top.symm)
  exact ⟨u,k,path,paid,ext,(same_result path run).symm ▸ strong,st⟩

private theorem active_list {x : Ctx} (nw : NodeWordsBound x.r) (lw : ListWordsBound x.r)
    {σ m} (frame : Frame x σ m) (res : Answer (List (Vec x.a.n)))
    (reach : ∀ xs, res = .ok xs → Except.ok xs ∈ (build x.a.S x.d σ.level σ.c).value.support)
    (back : Back x (answerWords listWords res) m) :
    ∃ u k, Steps x.w leafReceive m u k ∧ k ≤ 4*unit x+16*(answerWords listWords res).length ∧
      SameOutside (footprint x.w) m u ∧ Landed x (ActiveFrame x) (afterList x σ res) u := by
  cases res with
  | error e => exact stop_receive e frame back (.ifPos 142 Controller.finishNested publishPacket)
  | ok xs =>
    by_cases root : σ.ctx = []
    · have width : WordBound x.a (answerWords listWords (.ok xs)) := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact Nat.zero_le _
        · exact lw _ _ _ _ frame.valid.node _ (reach xs rfl) v hv
      simpa only [afterList,root,deliver,Landed] using root_receive xs root frame back width
    · exact nested_receive nw lw σ xs root frame (reach xs rfl) back

def specOfKernel (x : Ctx) (nw : NodeWordsBound x.r) (lw : ListWordsBound x.r)
    (kernel : RightKernel x) : Spec code x where
  Frame := ActiveFrame x
  stable _ _ _ h := h.keep
  start := start_active x
  action _ _ _ f := active_action f
  prepOffset _ _ _ top h := active_offset h top
  prepLeaf _ _ _ top h := by
    obtain ⟨u,k,run,le,ext,f,st⟩ := prepare_leaf h.toFrame top nw
    exact ⟨u,k,run,le,ext,⟨f,by simp [top]⟩,st⟩
  prepMerge _ _ xs ys _ top h := by
    obtain ⟨u,k,run,le,ext,f,st⟩ := prepare_merge h.toFrame xs ys top lw
    exact ⟨u,k,run,le,ext,⟨f,by simp [top]⟩,st⟩
  recvLeaf σ _ res g top sup h := active_list nw lw h.toFrame res
    (fun xs he => leaf_result x σ g top xs (he ▸ sup))
  recvMerge σ _ xs ys res g top sup h := active_list nw lw h.toFrame res
    (fun zs he => merge_result x σ g xs ys top zs (he ▸ sup))
  recvOffset _ _ res _ top sup h back := by
    cases res with
    | error e => exact stop_receive e h.toFrame back (.seq (block Controller.reload) Controller.push)
    | ok v => exact push_active kernel nw v top h sup back

abbrev Kernels := ∀ x : Ctx, ReductionSpec x.r → GridGeometry x.r → NodeWordsBound x.r →
  ListWordsBound x.r → RightKernel x

theorem correctOfKernels (kernels : Kernels) : Correct code :=
  fun x hr geo nw lw => ⟨specOfKernel x nw lw (kernels x hr geo nw lw)⟩

end LinftySVP.Layered.Main.Impl.Build
