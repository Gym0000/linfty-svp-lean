import LinftySVP.Layered.Impl.Terminal.PricedBudgetCall
import LinftySVP.Layered.Impl.Terminal.PortFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Termination Merge

theorem budget_room (x : ScanPacket) (sz : sized x.w x.a 8 x.req.payload) :
    x.c.ptr+4 ≤ x.w.hi ∧ x.s+3 < x.c.ptr-1 ∧ Wcap x.a.n x.a.S ≤ x.w.hi := by
  have child : x.c.ptr=x.s+page x.a.n x.a.S := by simp [c,s,req,Frame.spill,childWindow,Window.atOffset,Site.spill]
  have top := sz.1; change x.s+8*page x.a.n x.a.S ≤ x.w.hi at top
  have used := Machine.workspace_room x.a (l := 0) (r := 0) (Nat.zero_le _) (Nat.zero_le _)
  have big : 45 ≤ page x.a.n x.a.S := by unfold Machine.used Machine.fixedSlots at used; omega
  have fee := Query.budget_le_page x.a.n x.a.S
  omega

theorem priced_query (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (x : ScanPacket) (size : sized x.w x.a 8 x.req.payload) (fit : x.Fits) (report : Bool) {m : Memory} {left fee : ℕ}
    (h : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) left m) (lw : left ≤ Wcap x.a.n x.a.S) (fw : fee ≤ Wcap x.a.n x.a.S)
    (live : m 4=1) (mode : m (x.s+4)=(if report then 2 else 1))
    (feeCell : report=true → m (x.s+8)=fee) (setupCell : report=false → m (x.s+27)=fee) :
    ∃ u k, Steps x.w (.seq (s.part .terminalQuery) (firstCall s)) m u k ∧ k ≤ 27+guardCost ∧ SameOutside (footprint x.w) m u ∧
      Budget.ReturnState x.req x.w x.c x.areas.incumbent (2*x.a.n) left fee m u := by
  have room := x.budget_room size; have low := fit.low; have sp := fit.spill_limit; have split := fit.split; have top := fit.parent
  obtain ⟨t,j,query,b,f,child,count,price⟩ := Query.pending_path (w := x.w) (len := x.req.payload.length) (c := x.c.ptr) (left := left)
    (fee := fee) (setup := fee) report h.base (Packet.head h.packet) live h.child h.balance mode feeCell setupCell
    (by change x.s+27 < x.c.ptr; omega) top (lw.trans room.2.2) (by simpa only [ite_self] using fw.trans room.2.2)
  have reg (i : ℕ) (hi : i≤2) := f i (by interval_cases i <;> decide)
  have heap (i : ℕ) (hi : 257 < i) := f i (by simp [Query.writes,show ctl=256 by rfl]; omega)
  have base := x.w.above
  have next : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) left t := ⟨(reg 0 (by decide)).trans h.base,(reg 1 (by decide)).trans h.breakReg,
    (reg 2 (by decide)).trans h.top,fun i hi => (heap _ (by omega)).trans (h.packet i hi),(heap x.s low).trans h.child,
    (heap (x.s+1) (by omega)).trans h.incumbent,(heap (x.s+2) (by omega)).trans h.sizeReg,(heap (x.s+3) (by omega)).trans h.balance⟩
  obtain ⟨u,k,call,fee_,g,ret⟩ := Budget.priced_call s own ad gd x.a x.w x.req size left fee x.areas.incumbent (2*x.a.n) next lw fw
    room.2.1 room.1 (by omega) fit.width child count (by simpa using price)
  have frame : Query.writes ⊆ footprint x.w := (by decide : Query.writes ⊆ Finset.range 258).trans Finset.subset_union_left
  rw [own.query]
  refine ⟨u,_,query.seq call,by omega,(f.mono frame).trans g,⟨ret.input,?_,ret.balance,ret.incumbent,ret.count,ret.statusReg,
    ret.flagReg,ret.parent,ret.breakReg,ret.top⟩⟩
  intro i lo hi ne
  exact (ret.saved i lo hi ne).trans (heap _ (by change x.s ≤ i at lo; omega))

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
