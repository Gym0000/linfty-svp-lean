import LinftySVP.Layered.Impl.Terminal.PricedPending
import LinftySVP.Layered.Impl.Terminal.ModelScanOpening

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory
open private Bootstrap.packed from LinftySVP.Layered.Impl.Terminal.OriginalBudget

theorem first_debit (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (x : ScanPacket) {r : Reduction} (hc : s.available r x.req x.w) (sz : sized x.w x.a 8 x.req.payload) (fit : x.Fits)
    {m : Memory} (ready : Layout.GuardReady x.a x.w x.grid x.center x.left x.right x.original m) :
    ∃ u k, Steps x.w (firstCall s) m u k ∧ k ≤ guardCost ∧ SameOutside (footprint x.w) m u ∧
      AfterFirst x.a x.w x.grid x.center x.left x.right x.original u := by
  let price := (1+x.left.length+x.right.length)*x.fee
  have dom := x.req.listsFit_of_domain r hc.1.2.1
  change x.left.length ≤ Lcap x.a.n ∧ x.right.length ≤ Lcap x.a.n at dom
  have paid : price ≤ Wcap x.a.n x.a.S := Bootstrap.first_reservation _ _ _ _ dom.1 dom.2
  have child : x.c.ptr=x.s+page x.a.n x.a.S := by simp [c,ScanPacket.s,req,Frame.spill,childWindow,Window.atOffset,Site.spill]
  have slot : m x.s=(x.c.ptr : ℤ) := child.symm ▸ ready.prices.child
  have inc := ready.arena ⟨(1,167),x.areas.incumbent⟩ (by simp [areas,ScanPacket.s,req,Layout.areaBindings])
  have len := ready.wire ⟨(2,151),Layout.stride x.a.n⟩ (by simp [Layout.wireBindings])
  have balance : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) (Wcap x.a.n x.a.S) m :=
    ⟨ready.packet.base,ready.packet.brkReg,ready.packet.top,Bootstrap.packed ready.packet,slot,inc,len,ready.prices.balance⟩
  have room := x.budget_room sz; have chain := fit.spill_limit; have split := fit.split; have top := fit.parent
  obtain ⟨u,k,call,b,frame,out⟩ := Budget.priced_call s own ad gd x.a x.w x.req sz (Wcap x.a.n x.a.S) price
    x.areas.incumbent (2*x.a.n) balance le_rfl paid room.2.1 room.1 (by omega) fit.width ready.child ready.balance ready.amount
  have ok : u 3=1 := by simpa [Budget.flag,paid] using out.flagReg
  exact ⟨u,k,call,b,frame,m,ready,out,ok,(by simpa [Budget.status,paid] using out.statusReg)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
