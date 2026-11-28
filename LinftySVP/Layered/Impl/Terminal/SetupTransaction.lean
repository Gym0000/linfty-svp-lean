import LinftySVP.Layered.Impl.Terminal.ExactGroupBuild
import LinftySVP.Layered.Impl.Terminal.PricedPending
import LinftySVP.Layered.Impl.Terminal.ModelGroupCursor

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Seek

theorem setup_transaction (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    {x : ScanPacket} {d : Catalog x} {g : View x} {m : Memory} {b : Candidate x.a.B} {credit fee : ℕ}
    (sz : sized x.w x.a 8 x.req.payload) (fit : x.Fits) (live : LiveData d b credit m) (link : Attached d g)
    (seeds : g.Inputs m) (nxt : m (x.s+20)=g.stop) (on : m 4=1) (phase : m (x.s+4)=1) (price : m (x.s+27)=fee) (paid : fee ≤ credit) :
    ∃ u t, Steps x.w (.seq (.seq (s.part .terminalQuery) (firstCall s)) (livePart s)) m u t ∧
      t ≤ 27+guardCost+buildCost g ∧ SameOutside (footprint x.w) m u ∧ LiveData d b (credit-fee) u ∧
      g.Heap u ∧ u 25=0 ∧ u (x.s+4)=1 ∧ u (x.s+20)=g.stop := by
  obtain ⟨mid,k,ask,cost,f,ret⟩ := priced_query s own ad gd x sz fit false live.wallet live.cap (paid.trans live.cap)
    on phase (by intro h; cases h) (fun _ => price)
  have after := live.guard fit ret
  have go : mid 3=1 := by simpa [Budget.flag,paid] using ret.flagReg
  have gap := fit.spill_limit; have low := fit.low; have split := fit.split; have top := fit.parent
  have saved (j : ℕ) (lo : x.s ≤ j) (hi : j < x.c.ptr-1) (ne : j≠x.s+3) := ret.saved j lo hi ne
  have slot (i : ℕ) (hi : i < 44) (ne : i≠3) := saved (x.s+i) (by omega) (by omega) (by omega)
  have buf := d.buffer_room fit
  have inputs : g.Inputs mid := seeds.transport (fun j hj ne => by rw [link.spill]; exact slot j hj ne)
    (fun j base lim => by rw [link.records] at base; rw [link.countBase] at lim; exact saved j (by omega) (by omega) (by omega))
  obtain ⟨u,j,run,b,g',state,fields,ok,mode,next⟩ := exact_build s own fit after link inputs go ((slot 4 (by decide) (by decide)).trans phase)
    ((slot 20 (by decide) (by decide)).trans nxt)
  exact ⟨u,_,ask.seq run,by omega,f.trans g',state,fields,ok,mode,next⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
