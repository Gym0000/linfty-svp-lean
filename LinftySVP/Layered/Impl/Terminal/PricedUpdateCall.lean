import LinftySVP.Layered.Impl.Terminal.PricedChildren
import LinftySVP.Layered.Impl.ReduceBasis.ArrayFrame
import LinftySVP.Layered.Impl.Terminal.CandidateInvoke

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Update
open Algorithm Structured Model Kit Termination Merge
open private Update.before_prepare from LinftySVP.Layered.Impl.Terminal.UpdateInvoke
open scoped Classical

theorem priced_call (s : Image) (own : Installed s) (ad : Adapters.Installed s) (cand : s.part .candidate=Candidate.code)
    (a : Input) (w : Window) (p : Request a .terminal) (size : sized w a p.levels p.payload)
    (b : Candidate a.B) (v : Vec a.n) {m : Memory} (temp dst left : ℕ) (wallet : Wallet a w p dst (2*a.n) left m)
    (bounded : (Request.update b v).widthOK) :
    let c := childWindow p w (Site.spill p)
    let h := Frame.spill p w
    let q := Request.update b v
    h+3 < dst → dst+2*a.n ≤ c.ptr-1 → w.ptr < temp → temp+q.payload.length ≤ c.ptr-1 →
    m 7=c.ptr → m 16=temp → m 18=q.payload.length → Packet.Stored m temp q.payload →
    ∃ u k, Steps w (s.invoke .reportUpdate (s.part .candidate)) m u k ∧ k ≤ updateCost a b v ∧
      ReturnState p w c dst (Model.update b v) m u ∧ SameOutside (footprint w) m u := by
  intro c h q low gap parent before child src n original
  have shape := (Site.reportUpdate.layout p q w size trivial).2.2.2
  change sized c a 2 q.payload at shape
  have space := shape.1
  have top : c.hi=w.hi := by simp [c,childWindow,Window.atOffset]
  have width : c.width=w.width := by simp only [c,childWindow,Window.atOffset]
  have above := w.above
  have headroom : w.ptr < h := by dsimp [h,Frame.spill]; omega
  have length : q.payload.length=2+2*a.n*a.n+4*a.n := update_payload_length a b v
  have cheap := (payload_fits_word a).trans (size.2.trans (show w.width ≤ (w.env 0).width by simp [Window.env]; omega))
  have words := fun z (hz : z ∈ q.payload) => (bounded z hz).trans cheap
  obtain ⟨t,stage,f,packet⟩ := prepare_path (w := w) (c := c) wallet.base wallet.breakReg wallet.top child src n parent before top
    (by change c.ptr+1+q.payload.length ≤ c.hi; omega) original words
  obtain ⟨y,k,core,kb,g,back,br,_,reply⟩ := update_site s ad cand a w c b v (by omega) (by omega) (by omega) top width packet shape bounded
  let ws := wordsV (Model.update b v).val
  have len : ws.length=2*a.n := vector_length _
  have fresh : ∀ z ∈ ws, bits z ≤ (w.env 0).width := by
    dsimp only [ws]; rw [Candidate.update_words_if]; split
    · exact fun z hz => words z (List.mem_append_right _ hz)
    · exact fun z hz => words z (List.mem_append_left _ (List.mem_append_right _ hz))
  have same (i : ℕ) (lo : w.ptr ≤ i) (hi : i < c.ptr-1) : y i=m i :=
    (g i (by simp [footprint,Finset.mem_Ico]; omega)).trans (Update.before_prepare f lo hi)
  have slot (i : ℕ) (hi : i ≤ 2) := same (h+i) (by omega) (by omega)
  obtain ⟨u,last,_,_,_,_,_,_,_⟩ := receive_path (w := w) (c := c) back br ((same w.ptr le_rfl (by omega)).trans (Packet.head wallet.packet))
    ((show y h=m h from slot 0 (by decide)).trans wallet.child) ((slot 1 (by decide)).trans wallet.incumbent)
    (by rw [len]; exact (slot 2 (by decide)).trans wallet.sizeReg)
    (by change w.ptr+p.payload.length+3 < dst; dsimp [h,Frame.spill] at low; omega) (by rw [len]; exact gap)
    (by change c.ptr+1+ws.length ≤ w.hi; rw [len]; omega) reply fresh
  have all : Steps w (s.invoke .reportUpdate (s.part .candidate)) m u ((8*q.payload.length+12)+(k+(8*ws.length+23))) := by
    rw [Image.invoke,own.prepareUpdate,own.receiveUpdate]; exact stage.seq (core.seq last)
  obtain ⟨v',j,run,_,return_,frame⟩ := CandidateRun.invoke s own ad cand a w p size b v temp dst left wallet low gap parent before child src n original
  obtain ⟨e,raw⟩ := run; have eq := ReduceBasis.ArrayKernel.uniqueMemory all raw
  exact ⟨u,_,all,by rw [len]; exact Nat.add_le_add_left (Nat.add_le_add_right kb _) _,eq.symm ▸ return_,eq.symm ▸ frame⟩

end LinftySVP.Layered.Main.Impl.Terminal.Update
