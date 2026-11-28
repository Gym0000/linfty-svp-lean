import LinftySVP.Layered.Impl.Terminal.PricedUpdateCall
import LinftySVP.Layered.Impl.Terminal.ReportTransaction

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Compose Moments Merge

theorem priced_report (s : Image) (own : Installed s) (ad : Adapters.Installed s) (cand : s.part .candidate=Candidate.code)
    {r : Reduction} (spec : ReductionSpec r) (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) (original best : Candidate a.B)
    (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID) (m : Memory) (temp dst left : ℕ) :
    let p := Request.terminal (a := a) d z xs ys original
    let sp := Frame.spill p w
    let c := childWindow p w (Site.spill p)
    let diff := (OccurrenceList.ofList xs).value i - (OccurrenceList.ofList ys).value j
    TerminalAt r a d z xs ys → (Request.update best diff).widthOK → sized w a 8 p.payload → p.widthOK → Wallet a w p dst (2*a.n) left m → m 3=1 → m (sp+4)=2 →
    Report.Slots (m.update 244 sp) sp a.n (rowAddr (Packet.leftPtr w a.n) a.n i.val)
      (rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val) dst temp c.ptr →
    Packet.Stored m temp (Report.prefixWords a best) → sp+Machine.fixedSlots≤temp → dst=temp+1+(wordsB a.B).length →
    dst+2*a.n+2*a.n ≤ c.ptr-1 → c.ptr≤w.hi →
    ∃ u k, Steps w (livePart s) m u k ∧ k ≤ (84+60*rowBits a d)*a.n+45+updateCost a best diff ∧
      SameOutside (footprint w) m u ∧ Commit a w p temp dst (Model.update best diff) m u := by
  intro p sp c diff reached bound sz wide wallet live phase slots prefix_ gap layout fits parentRoom
  obtain ⟨v,k,report,b,world,data,ptr,src,words,go,tag⟩ := Report.paid_path spec best reached i j sz wallet.packet wallet.base phase slots prefix_
    rfl gap layout (by omega) parentRoom
  obtain ⟨v',_,check,_,narrow,_,_,_,_,_,_⟩ := paid_pair best wide i j sz wallet.packet wallet.base phase slots prefix_
    rfl gap layout (by omega) parentRoom
  have eq := ReduceBasis.ArrayKernel.uniqueMemory report check
  have f : SameOutside (pairWrites dst a.n) m v := eq.symm ▸ narrow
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
  obtain ⟨u,q,update,bq,_,frame⟩ := Update.priced_call s own ad cand a w p sz best diff temp dst left now bound
    (by change sp+3 < dst; omega) (by change dst+2*a.n ≤ c.ptr-1; omega) (by omega) cap ptr src words data
  have room : ctl < w.hi := by change 256 < w.hi; omega
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have picked := Steps.ifTrue (r := (3 : Fin 256)) (b := .skip) (by change 0 < v 3; omega) room (show bits (v 3) ≤ _ from go ▸ one) update
  have yes := Steps.ifTrue (r := (3 : Fin 256)) (b := .skip) (by change 0 < m 3; omega) room (show bits (m 3) ≤ _ from live ▸ one) (report.seq picked)
  have all : Steps w (livePart s) m u (1+(k+(1+q))) := by
    rw [show livePart s=Image.whenLive (.seq terminalReport (Image.whenLive (s.invoke .reportUpdate (s.part .candidate)))) from by simp [livePart,own.report]]
    exact yes
  obtain ⟨z,_,raw,_,post⟩ := report_update s own ad cand a w d z xs ys original best i j m temp dst left sz wide wallet live phase
    slots prefix_ gap layout fits parentRoom
  obtain ⟨_,r'⟩ := raw
  have memory := ReduceBasis.ArrayKernel.uniqueMemory all r'
  exact ⟨u,_,all,by omega,world.trans frame,memory.symm ▸ post⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
