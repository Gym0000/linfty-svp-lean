import LinftySVP.Layered.Impl.Terminal.CandidateCopyback

/-! Complete physical C2 round trip for termination on every selector.
The parked incumbent is overwritten with the returned vector. All other
parked cells below the child's backlink are restored. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
open Algorithm Structured Model Kit Termination
open scoped Classical
open private Update.before_prepare Update.prepare_subset Update.receive_subset from LinftySVP.Layered.Impl.Terminal.UpdateInvoke

def invokeFuel (a : Input) := (8*(2+2*a.n*a.n+4*a.n)+12)+((steps a+4)+(8*(2*a.n)+23))

private theorem stage_update (a : Input) (w c : Window) (b : Candidate a.B) (v : Vec a.n) (temp : ℕ) (m : Memory)
    (base : m 0=w.ptr) (br : m 1=257) (top : m 2=w.hi) (child : m 7=c.ptr) (source : m 16=temp)
    (count : m 18=(Request.update b v).payload.length) (low : w.ptr<temp) (gap : temp+(Request.update b v).payload.length ≤ c.ptr-1)
    (atTop : c.hi=w.hi) (room : c.ptr+1+(Request.update b v).payload.length ≤ c.hi)
    (data : Packet.Stored m temp (Request.update b v).payload) :
    ∃ t, FuelPath prepareReportUpdate m t (8*(Request.update b v).payload.length+12) ∧
      SameOutside (Update.prepareWrites c (Request.update b v).payload.length) m t ∧ Update.Staged w c (Request.update b v).payload t := by
  obtain ⟨t,prepare,fr,stage⟩ := Update.prepare_path (w := padded a b v w) (c := c) base br top child source count
    low gap atTop room data (packet_width a w b v).1
  exact ⟨t,⟨_,prepare⟩,fr,⟨stage.parent,stage.child,stage.zero,stage.link,stage.data⟩⟩

theorem invoke (s : Image) (own : Installed s) (ad : Adapters.Installed s) (cand : s.part .candidate=Candidate.code)
    (a : Input) (w : Window) (p : Request a .terminal) (size : sized w a p.levels p.payload)
    (b : Candidate a.B) (v : Vec a.n) {m : Memory} (temp dst left : ℕ) (wallet : Wallet a w p dst (2*a.n) left m) :
    let c := childWindow p w (Site.spill p)
    let h := Frame.spill p w
    let q := Request.update b v
    h+3 < dst → dst+2*a.n ≤ c.ptr-1 → w.ptr < temp → temp+q.payload.length ≤ c.ptr-1 →
    m 7=c.ptr → m 16=temp → m 18=q.payload.length → Packet.Stored m temp q.payload →
    ∃ u k, FuelPath (s.invoke .reportUpdate (s.part .candidate)) m u k ∧ k ≤ invokeFuel a ∧
      Update.ReturnState p w c dst (Model.update b v) m u ∧ SameOutside (footprint w) m u := by
  intro c h q start room low tmpFit child source count data
  have shape := (Site.reportUpdate.layout p q w size trivial).2.2.2
  change sized c a 2 q.payload at shape
  have sz : c.ptr+q.payload.length+1+2*page a.n a.S ≤ c.hi := shape.1
  have cover : c.hi=w.hi := by simp only [c,childWindow,Window.atOffset]
  have high : w.ptr<h := by dsimp [h,Frame.spill]; omega
  have above := w.above
  have args : q.payload.length=2+2*a.n*a.n+4*a.n := update_payload_length a b v
  obtain ⟨stage,pre,f,prepared⟩ := stage_update a w c b v temp m wallet.base wallet.breakReg wallet.top child source count
    low tmpFit cover (by change c.ptr+1+q.payload.length ≤ c.hi; omega) data
  obtain ⟨mid,k,run,bound,g,back,br,top,out⟩ := site_run s ad cand a w c b v shape prepared (by omega)
  have safe (i : ℕ) (lo : w.ptr ≤ i) (stop : i < c.ptr-1) : mid i=m i :=
    (g i (by simp [footprint,Finset.mem_Ico]; omega)).trans (Update.before_prepare f lo stop)
  obtain ⟨u,last,fr,ret⟩ := copyback a w c p b v dst left m mid wallet back br (top.trans (congrArg Nat.cast cover))
    out safe rfl start room (by omega)
  have full := pre.seq (run.seq ⟨_,last⟩)
  have installed : s.invoke .reportUpdate (s.part .candidate) =
      .seq prepareReportUpdate (.seq (s.call .reportUpdate (s.part .candidate)) receiveReportUpdate) := by
    rw [Image.invoke,own.prepareUpdate,own.receiveUpdate]
  have childFrame : footprint c ⊆ footprint w := by
    intro i hi; simp [footprint,Finset.mem_Ico,cover] at hi ⊢; omega
  have pf : SameOutside (footprint w) m stage := f.mono (Update.prepare_subset (c := c) (w := w) (n := q.payload.length)
    (by omega) (by omega))
  have rf : SameOutside (footprint w) mid u := fr.mono (Update.receive_subset (w := w) (dst := dst) (n := 2*a.n) (by omega) (by omega))
  refine ⟨u,_,installed.symm ▸ full,?_,ret,(pf.trans (g.mono childFrame)).trans rf⟩
  unfold invokeFuel; rw [args]; omega

end LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
