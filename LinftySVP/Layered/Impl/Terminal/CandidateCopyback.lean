import LinftySVP.Layered.Impl.Terminal.CandidateSite
import LinftySVP.Layered.Impl.Terminal.GroupBudgetFields
import LinftySVP.Layered.Impl.Terminal.Charge

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
open Algorithm Structured Model Kit
open scoped Classical
open private Update.receive_outside from LinftySVP.Layered.Impl.Terminal.UpdateInvoke
open private Update.doneWrites from LinftySVP.Layered.Impl.Terminal.UpdateReturn

theorem packet_width (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) :
    let W := ((padded a b v w).env 0).width
    (∀ z ∈ (Request.update b v).payload, bits z ≤ W) ∧ (∀ z ∈ wordsV (Model.update b v).val, bits z ≤ W) := by
  intro W
  have fit : wordBound a b v ≤ W := by
    have K := (widths a b v w).1; change 4*wordBound a b v+1 ≤ W at K; omega
  have small (z : ℤ) (h : z ∈ (Request.update b v).payload) := (words a b v h).trans fit
  refine ⟨small,?_⟩
  rw [Candidate.update_words_if]
  split
  · exact fun z hz => small z (List.mem_append_right _ hz)
  · exact fun z hz => small z (List.mem_append_left _ (List.mem_append_right _ hz))

theorem copyback (a : Input) (w c : Window) (p : Request a .terminal) (b : Candidate a.B) (v : Vec a.n)
    (dst left : ℕ) (m t : Memory) (wallet : Wallet a w p dst (2*a.n) left m)
    (back : t 0=w.ptr) (br : t 1=257) (top : t 2=w.hi)
    (reply : Packet.Stored t (c.ptr+1) (wordsV (Model.update b v).val))
    (parent : ∀ i, w.ptr ≤ i → i < c.ptr-1 → t i=m i)
    (child : c=childWindow p w (Site.spill p)) (low : Frame.spill p w+3 < dst)
    (gap : dst+2*a.n ≤ c.ptr-1) (room : c.ptr+1+2*a.n ≤ w.hi) :
    ∃ u, Steps (padded a b v w) receiveReportUpdate t u (8*(2*a.n)+23) ∧
      SameOutside (Update.receiveWrites dst (2*a.n)) t u ∧ Update.ReturnState p w c dst (Model.update b v) m u := by
  let e := padded a b v w
  let h := Frame.spill p w
  let output := wordsV (Model.update b v).val
  have len : output.length=2*a.n := vector_length _
  have hp : w.ptr<h := by dsimp [h,Frame.spill]; omega
  change h+3 < dst at low
  have input : Packet.Stored t w.ptr ((p.payload.length : ℤ)::p.payload) := by
    intro i hi
    have ix : w.ptr+i<h := by dsimp [h,Frame.spill]; simp only [List.length_cons] at hi; omega
    exact (parent _ (by omega) (by omega)).trans (wallet.packet i hi)
  have cell (i : ℕ) (hi : i≤2) := parent (h+i) (by omega) (by omega)
  have saved : t h=(c.ptr : ℤ) := by rw [parent _ hp.le (by omega),child]; exact wallet.child
  have cnt : t (h+2)=(output.length : ℤ) := by rw [len]; exact (cell 2 (by decide)).trans wallet.sizeReg
  obtain ⟨u,path,f,data,src,n,status,flag,spent⟩ := Update.receive_path (w := e) (c := c)
    (len := p.payload.length) back br (Packet.head input) saved ((cell 1 (by decide)).trans wallet.incumbent) cnt
    (by change w.ptr+p.payload.length+3<dst; dsimp [h,Frame.spill] at low; omega)
    (by rw [len]; exact gap) (by rw [len]; exact room) reply (packet_width a w b v).2
  have kept (i : ℕ) (lo : w.ptr ≤ i) (outside : i<dst ∨ dst+output.length ≤ i) := f i (Update.receive_outside lo outside)
  have regs (i : ℕ) (lo : i≤2) := f i (by
    have above := w.above
    simp [Update.receiveWrites,Update.reloadWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,Update.doneWrites,Finset.mem_Ico]; omega)
  have out : Update.ReturnState p w c dst (Model.update b v) m u := by
    refine ⟨?_,fun i base le away => (kept i (by change h ≤ i at base; omega) away).trans (parent i (by change h ≤ i at base; omega) le),
      data,src,n,status,flag,(regs 0 (by decide)).trans back,(regs 1 (by decide)).trans br,(regs 2 (by decide)).trans top,spent⟩
    intro i hi
    have ix : w.ptr+i<h := by dsimp [h,Frame.spill]; simp only [List.length_cons] at hi; omega
    exact (kept _ (by omega) (Or.inl (by omega))).trans (input i hi)
  rw [← len]; exact ⟨u,path,f,out⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
