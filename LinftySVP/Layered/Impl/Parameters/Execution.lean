import LinftySVP.Layered.Impl.Parameters.InverseFrame
import LinftySVP.Layered.Impl.Parameters.Endpoints
import LinftySVP.Layered.Impl.Parameters.PacketFinish
import LinftySVP.Layered.Impl.Parameters.Billing

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters
open Algorithm Structured Model Kit
set_option backward.isDefEq.respectTransparency true

private theorem prepareOutput (a : Input) {m : Memory} (s : Endpoints.Result a (rootWindow a) m) :
    let w := rootWindow a
    ∃ u k, Steps w Dimensions.code m u k ∧ k ≤ Dimensions.fuel a.n ∧
      SameOutside (footprint w) m u ∧ Packet.Before a w u := by
  let w := rootWindow a
  have dim : m (w.ptr+1) = a.n := s.matrix 0 (by simp [wordsB])
  have lo := w.above
  have rootLow := (rootWindow a).above
  have fits := Packet.output_room a
  have room : w.ptr+1 < w.hi := by
    change Packet.gridPtr w (wordsB a.B).length+2*Grid.count a ≤ w.hi at fits
    unfold Packet.gridPtr Packet.countPtr Packet.configPtr at fits; omega
  obtain ⟨u,k,did,bound,frame,regs⟩ := Dimensions.path (w := w) a le_rfl s.base dim room
  have bank : Dimensions.writes ⊆ Finset.range 258 := by decide
  have data := s.matrix.keep frame (by omega) bank
  refine ⟨_,_,did,bound,frame.mono (bank.trans Finset.subset_union_left),data,
    (frame _ (fun h => by have := Finset.mem_range.mp (bank h); omega)).trans s.len,
    (frame 0 (by decide)).trans s.base,(frame 1 (by decide)).trans s.brk,(frame 2 (by decide)).trans s.top,
    (frame 221 (by decide)).trans s.dim,regs,⟨(frame 200 (by decide)).trans s.lower.num,
      (frame 201 (by decide)).trans s.lower.den⟩,⟨(frame 202 (by decide)).trans s.upper.num,
      (frame 203 (by decide)).trans s.upper.den⟩⟩

/-- Physical root input, full tagged configuration, and the same execution's
step bound and frame. The bound is independent of every uninitialized word. -/
theorem path (a : Input) {m : Memory} (data : PacketData (rootWindow a) (wordsB a.B) m) :
    let w := rootWindow a
    ∃ u k, Steps w code m u k ∧ k ≤ Billing.total a ∧
      SameOutside (footprint w) m u ∧ PacketData w (0::ctx a) u := by
  obtain ⟨v,i,inv,ib,ifrm,header,table⟩ := InverseMatrix.path_with_header a le_rfl (InverseInput.rootSpace a) data
  obtain ⟨s,j,ends,jb,jfrm,info⟩ := Endpoints.path a table header
  obtain ⟨t,l,dims,lb,lfrm,order⟩ := prepareOutput a info
  have cap := Packet.output_room a
  obtain ⟨z,prepare,zfrm,built⟩ := Packet.begin_run a order le_rfl ((Nat.le_add_right ..).trans cap)
  obtain ⟨u,k,last,kb,kfrm,out⟩ := Packet.grid_finish a built le_rfl cap
  refine ⟨u,_,inv.seq (ends.seq (dims.seq (prepare.seq last))),?_,(((ifrm.trans jfrm).trans lfrm).trans zfrm).trans kfrm,out⟩
  unfold Billing.total
  unfold Endpoints.scanFuel at jb
  omega

end LinftySVP.Layered.Main.Impl.Parameters
