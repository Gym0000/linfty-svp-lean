import LinftySVP.Layered.Impl.Terminal.FirstDebit
import LinftySVP.Layered.Impl.Terminal.ModelFirstNext
import LinftySVP.Layered.Impl.Terminal.StartupAllowance
import LinftySVP.Layered.Impl.Terminal.ScanHandoff

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Structured Model Kit Termination ScanPacket Directory Directory.ModelGroups Search.Terminal

theorem first_events (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    {r : Reduction} (x : ScanPacket) (hc : s.available r x.req x.w) (size : sized x.w x.a 8 x.req.payload)
    (fit : x.Fits) (ne : Component.HasEntries x.left x.right) {m : Memory} (entry : PacketData x.w x.req.payload m) :
    ∃ (t u : Memory) (d : Catalog x) (mode : State x) (k : ℕ), Steps x.w (s.part .terminalStart) m t 16 ∧
      0 < t 4 ∧ bits (t 4) ≤ (x.w.env 0).width ∧ SameOutside (footprint x.w) m t ∧
      Steps x.w (firstBody s) t u k ∧ SameOutside (footprint x.w) t u ∧
      LiveData d x.original (reserved x.a x.total) u ∧ mode.atMem d x.original u ∧ mode.events=(groupsOf x).flatMap (Events.forGroup x) ∧
      (∀ i, (d.masks i).val=Occurrences.mask x i) ∧ 16+1+k+2+3+(16*x.a.n+12)+mode.credit ≤ (1+x.total)*x.fee := by
  obtain ⟨t,q,k₁,start,on,word,ask,b₁,f,g,ready⟩ := Bootstrap.original_first_guard entry hc.1.2.1 size hc.1.2.2 ne
  obtain ⟨v,k₂,check,b₂,h,paid⟩ := first_debit s own ad gd x hc size fit ready
  obtain ⟨mid,k₃,src,dst,dir,b₃,i,off,ok,order⟩ := Occurrences.model_report s own x paid hc size
  obtain ⟨d,data,_,actual,mask,phase,first⟩ := Occurrences.model_wallet x paid fit hc.1.2.1 i off ok order
  obtain ⟨_,digits,j,pivot⟩ := Label.terminal_pivot hc.1.2.1.1
  have sorted : d.stream=flatten x (groupsOf x) := actual.trans (actual_groups x j pivot (digits j))
  obtain ⟨u,k₄,go,b₄,last,live,begins⟩ := checked_opening hc.1.2.1 hc.1.2.2 size fit data phase first ok
  have tail : d.stream.drop 0=flatten x (groupsOf x) := by simpa only [List.drop_zero] using sorted
  obtain ⟨mode,at_,rest,bound⟩ := after_begins fit live (groupsOf x) (List.Sublist.refl _) tail (sorted ▸ begins)
  have price := startup_price x (sorted ▸ d.size)
  rw [sorted,(lookahead x (groupsOf x) (List.Sublist.refl _))] at b₄
  have qr : Steps x.w (s.part .terminalQuery) t q k₁ := own.query.symm ▸ ask
  have core := qr.seq (check.seq (dir.seq (own.next.symm ▸ go)))
  have outer := ((g.trans h).trans (i.mono (directory_area x fit))).trans (last.mono (navigation_area x fit))
  exact ⟨t,u,d,mode,_,own.start.symm ▸ start,on,word,f,core,outer,live,at_,rest,mask,by omega⟩

end LinftySVP.Layered.Main.Impl.Terminal.Execution
