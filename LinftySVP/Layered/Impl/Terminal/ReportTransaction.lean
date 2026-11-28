import LinftySVP.Layered.Impl.Terminal.CandidateInvoke
import LinftySVP.Layered.Impl.Terminal.ReportPairRaw

/-! A live report and its installed C2 call as one deterministic program.
Only the current incumbent and current proposal may change in the parked
spill. The updated C2 prefix is available for the next real occurrence. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Compose Moments
open private Termination.accommodates Termination.enlarge from LinftySVP.Layered.Impl.Terminal.RawPath
open private Report.append_stored from LinftySVP.Layered.Impl.Terminal.Report

theorem FuelPath.yes {r : Fin 256} {yes no : Text} {m u k} (p : FuelPath yes m u k) (on : 0 < m r.val) :
    FuelPath (.ifPos r yes no) m u (1+k) := by
  obtain ⟨w,body⟩ := p
  obtain ⟨a,b,room,word⟩ := Termination.accommodates w (m r.val)
  exact ⟨_,Steps.ifTrue on room word (Termination.enlarge body a b)⟩

def reportFuel (a : Input) := 1+((84+60*payloadBits a)*a.n+43+(1+CandidateRun.invokeFuel a))

structure Commit (a : Input) (w : Window) (p : Request a .terminal) (temp dst : ℕ) (best : Candidate a.B)
    (before after : Memory) : Prop where
  prep : Packet.Stored after temp (Report.prefixWords a best)
  packet : Packet.Stored after w.ptr ((p.payload.length : ℤ)::p.payload)
  saved : ∀ j, Frame.spill p w ≤ j → j < (childWindow p w (Site.spill p)).ptr-1 →
    (j < dst ∨ dst+4*a.n ≤ j) → after j=before j
  base : after 0=w.ptr
  br : after 1=257
  top : after 2=w.hi
  flag : after 3=1
  status : after 25=0

theorem report_update (s : Image) (own : Installed s) (ad : Adapters.Installed s) (cand : s.part .candidate=Candidate.code)
    (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) (original best : Candidate a.B)
    (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID) (m : Memory) (temp dst left : ℕ) :
    let p := Request.terminal (a := a) d z xs ys original
    let sp := Frame.spill p w
    let c := childWindow p w (Site.spill p)
    let diff := (OccurrenceList.ofList xs).value i - (OccurrenceList.ofList ys).value j
    sized w a 8 p.payload → p.widthOK → Wallet a w p dst (2*a.n) left m → m 3=1 → m (sp+4)=2 →
    Report.Slots (m.update 244 sp) sp a.n (rowAddr (Packet.leftPtr w a.n) a.n i.val)
      (rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val) dst temp c.ptr →
    Packet.Stored m temp (Report.prefixWords a best) → sp+Machine.fixedSlots≤temp → dst=temp+1+(wordsB a.B).length →
    dst+2*a.n+2*a.n ≤ c.ptr-1 → c.ptr≤w.hi →
    ∃ u k, FuelPath (livePart s) m u k ∧ k ≤ reportFuel a ∧ Commit a w p temp dst (Model.update best diff) m u := by
  intro p sp c diff sz wide wallet live phase slots prefix_ gap layout fits parentRoom
  obtain ⟨v,k,report,b,f,data,ptr,src,words,go,tag⟩ := paid_pair best wide i j sz wallet.packet wallet.base phase slots prefix_
    rfl gap layout (by omega) parentRoom
  have above := w.above
  have low : w.ptr<sp := by dsimp [sp,Frame.spill]; omega
  change sp+44 ≤ temp at gap
  have keep (t : ℕ) (hi : 256 < t) (away : t<dst+2*a.n ∨ dst+4*a.n ≤ t) : v t=m t := f t (by
    simp only [pairWrites,Report.headerWrites,Difference.writes,Finset.mem_union,Finset.mem_Ico,not_or]
    exact ⟨by omega,Difference.scratch_high hi,by omega⟩)
  have orig : Packet.Stored v w.ptr ((p.payload.length : ℤ)::p.payload) := by
    intro t ht
    have tail : w.ptr+t<sp := by dsimp [sp,Frame.spill]; simp only [List.length_cons] at ht; omega
    exact (keep _ (by omega) (by omega)).trans (wallet.packet t ht)
  have reg (t : ℕ) (lo : t≤2) : v t=m t := f t (by
    have small : t ∉ Difference.scratch := by interval_cases t <;> decide
    simp [pairWrites,Report.headerWrites,Difference.writes,small,Finset.mem_Ico]; omega)
  have old (k : ℕ) (lo : k≤3) := keep (sp+k) (by omega) (by omega)
  have now : Wallet a w p dst (2*a.n) left v := ⟨(reg 0 (by decide)).trans wallet.base,(reg 1 (by decide)).trans wallet.breakReg,
    (reg 2 (by decide)).trans wallet.top,orig,(keep sp (by omega) (by omega)).trans wallet.child,
    (old 1 (by decide)).trans wallet.incumbent,(old 2 (by decide)).trans wallet.sizeReg,(old 3 (by decide)).trans wallet.balance⟩
  have cap : temp+(Request.update best diff).payload.length ≤ c.ptr-1 := by
    rw [basis_length] at layout; rw [update_payload_length a best diff]; omega
  obtain ⟨u,q,update,bq,ret,_⟩ := CandidateRun.invoke s own ad cand a w p sz best diff temp dst left now
    (by change sp+3 < dst; omega) (by change dst+2*a.n ≤ c.ptr-1; omega) (by omega) cap ptr src words data
  have joined := (show FuelPath terminalReport m v k from ⟨w,report⟩).seq
    (update.yes (no := .skip) (r := (3 : Fin 256)) (by change 0 < v 3; omega))
  have path := joined.yes (no := .skip) (r := (3 : Fin 256)) (by change 0 < m 3; omega)
  rw [show livePart s=Image.whenLive (.seq terminalReport (Image.whenLive (s.invoke .reportUpdate (s.part .candidate)))) from by simp [livePart,own.report]]
  have len := vector_length (Model.update best diff).val
  have saved (t : ℕ) (lo : sp ≤ t) (hi : t<c.ptr-1) (away : t<dst ∨ dst+4*a.n ≤ t) : u t=m t :=
    (ret.saved t lo hi (by rw [len]; omega)).trans (keep t (by omega) (by omega))
  have front := Packet.left (xs := [1]++wordsB a.B) (ys := wordsV best.val) prefix_
  have eqn : temp+([1]++wordsB a.B).length=dst := by rw [List.length_append,List.length_singleton,layout]; omega
  have pre : Packet.Stored u temp ([1]++wordsB a.B) := fun t ht =>
    (saved _ (by omega) (by omega) (by omega)).trans (front t ht)
  exact ⟨u,_,path,by unfold reportFuel; omega,
    ⟨Report.append_stored pre (eqn.symm ▸ ret.incumbent),ret.input,saved,ret.parent,ret.breakReg,ret.top,ret.flag,ret.success⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
