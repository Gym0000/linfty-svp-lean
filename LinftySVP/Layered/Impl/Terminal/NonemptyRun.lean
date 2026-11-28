import LinftySVP.Layered.Impl.Terminal.AllIterations
import LinftySVP.Layered.Impl.Terminal.CatalogOpening

/-! The complete physical terminal run for every nonempty pair of
occurrence lists. One ceiling covers all memories satisfying this port,
including every old scratch word and every untaken alternative. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Compose Directory

def fuel (x : ScanPacket) := 16+(1+bodyOnce x.a x.original x.total+2+((Wcap x.a.n x.a.S+1)*(x.loopFuel+3)+3))+
  (8*(2*x.a.n)+12)

private theorem start_run (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (x : ScanPacket) (hc : s.available r x.req x.w)
    (sz : sized x.w x.a 8 x.req.payload) (fit : x.Fits) (ne : Component.HasEntries x.left x.right) {m : Memory}
    (input : PacketData x.w x.req.payload m) :
    ∃ (t u : Memory) (k : ℕ) (d : Catalog x), Steps x.w (s.part .terminalStart) m t 16 ∧ 0 < t 4 ∧
      FuelPath (firstBody s) t u k ∧ k ≤ bodyOnce x.a x.original x.total ∧ Active d u := by
  obtain ⟨t,v,k₁,head,on,_,query,b₁,_,_,ready⟩ := Bootstrap.original_first_guard input hc.1.2.1 sz hc.1.2.2 ne
  obtain ⟨mid,k₂,e₂,call,b₂,paid⟩ := budget_path s own ad gd r sm x.a x.w x.grid x.center x.left x.right x.original hc sz v ready
  obtain ⟨b,k₃,e₃,report,b₃,atNext⟩ := live_part_path s own paid hc sz
  obtain ⟨d,data,phase,first,ok⟩ := initial_catalog x fit atNext
  have pos : 0 < x.total := by
    rcases ne with h|h <;> have p := List.length_pos_iff.mpr h <;> unfold total <;> omega
  obtain ⟨u,k₄,next,b₄,active⟩ := opening_next fit data pos phase first ok
  have hq : FuelPath (s.part .terminalQuery) t v k₁ := own.query.symm ▸ (show FuelPath terminalQuery t v k₁ from ⟨x.w,query⟩)
  have call' : FuelPath (firstCall s) v mid k₂ := ⟨e₂,call⟩
  have report' : FuelPath (livePart s) mid b k₃ := ⟨e₃,report⟩
  have next' : FuelPath (s.part .terminalNext) b u k₄ := own.next.symm ▸ next
  change k₃ ≤ directoryFuel x.a x.total+23 at b₃
  exact ⟨t,u,_,d,own.start.symm ▸ head,on,hq.seq (call'.seq (report'.seq next')),by unfold bodyOnce; omega,active⟩

theorem complete_run (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (cand : s.part .candidate=Candidate.code) (r : Reduction) (sm : SmallSolution s.cutoff.value) (x : ScanPacket)
    (ne : Component.HasEntries x.left x.right) (hc : s.available r x.req x.w) {m : Memory} (entry : (protocol r sm x.a x.w x.req).entry m) :
    ∃ (u : Memory) (j : ℕ) (tag : ℤ) (ws : List ℤ), FuelPath (s.text .terminal) m u j ∧ j ≤ x.fuel ∧
      ws.length=2*x.a.n ∧ PacketData x.w (tag::ws) u := by
  obtain ⟨_,heap,sz,rep⟩ := entry
  have fit := x.fits hc.1.2.1 sz
  obtain ⟨t,v,k,d,start,on,first,bound,active⟩ := start_run s own ad gd r sm x hc sz fit ne (packetData ⟨heap,rep⟩)
  obtain ⟨u,j,tag,ws,loop,b,len,data⟩ := all_iterations s own ad gd cand r sm x hc sz fit (active_control fit active)
  have gap := fit.spill_limit.1; have cap := fit.spill_limit.2; have split := fit.split; have hi := fit.parent; have low := fit.pre
  obtain ⟨z,finish,_,packet⟩ := end_fuel data (by omega) (by omega)
  have p : FuelPath (s.part .terminalStart) m t 16 := ⟨x.w,start⟩
  have all := p.seq ((first.more (r := (4 : Fin 256)) on loop).seq (own.finish.symm ▸ finish))
  exact ⟨z,_,tag,ws,all,by unfold fuel; omega,len,packet⟩

theorem nonempty_halts (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (cand : s.part .candidate=Candidate.code) : Component.NonemptyHalts s := by
  intro r sm a w d z xs ys b nonempty hc
  let x : ScanPacket := ⟨a,w,d,z,xs,ys,b⟩
  refine ⟨x.fuel,?_⟩
  rw [← Terminal.text_eq s own]
  intro st input live
  obtain ⟨u,k,_,_,path,bnd,_,_⟩ := complete_run s own ad gd cand r sm x nonempty hc input
  obtain ⟨run,stop,_⟩ := path.bounded (st := st) live bnd (P := fun _ => True) trivial
  exact ⟨run,stop⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
