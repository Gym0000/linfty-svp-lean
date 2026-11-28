import LinftySVP.Layered.Impl.Terminal.PricedPending
import LinftySVP.Layered.Impl.Terminal.PricedReport
import LinftySVP.Layered.Impl.Terminal.PaidIteration

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Search.Terminal Seek Moments

theorem exact_report (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (cand : s.part .candidate=Candidate.code) {r : Reduction} (spec : ReductionSpec r) (words : ReportWordsBound r)
    {x : ScanPacket} (hc : s.available r x.req x.w) (size : sized x.w x.a 8 x.req.payload) (fit : x.Fits)
    {d : Catalog x} {g : View x} {m : Memory} {b : Candidate x.a.B} {credit i k : ℕ} (hi : i < g.lefts.length) (j : Fin x.right.length)
    (h : LiveData d b credit m) (valid : incumbent x.a b) (link : Attached d g) (heap : g.Heap m) (next : m (x.s+20)=g.stop)
    (ticket : g.Ticket i k m) (addr : Seek.Addresses g.tables.spill (g.lhs+(g.lefts[i]'hi).val*g.stride) (g.rhs+j.val*g.stride) m)
    (paid : x.fee ≤ credit) :
    let l : Fin x.left.length := g.lefts[i]'hi
    let diff := (OccurrenceList.ofList x.left).value l-(OccurrenceList.ofList x.right).value j
    ∃ u t, Steps x.w (.seq (.seq (s.part .terminalQuery) (firstCall s)) (livePart s)) m u t ∧
      t ≤ 27+guardCost+((84+60*rowBits x.a x.grid)*x.a.n+45+updateCost x.a b diff) ∧ SameOutside (footprint x.w) m u ∧
      LiveData d (Model.update b diff) (credit-x.fee) u ∧ g.Heap u ∧ u (x.s+20)=g.stop ∧ u 25=0 ∧ u (x.s+4)=2 ∧
      u (x.s+24)=((g.first+i : ℕ):ℤ) ∧ u (x.s+25)=(g.position k : ℤ) := by
  intro l diff
  have phase : m (x.s+4)=2 := link.spill ▸ addr.phase
  obtain ⟨v,k₁,ask,askFee,f,ret⟩ := priced_query s own ad gd x size fit true h.wallet h.cap x.fee_affordable addr.active phase
    (fun _ => (h.backing.slots (8,x.fee) (by simp [Catalog.fields]))) (by intro no; cases no)
  have after := h.guard fit ret
  have low := fit.low; have split := fit.split; have cap := fit.spill_limit; have top := fit.parent; have tmp := fit.head
  have at_ (a : ℕ) (lt : a < 44) (ne : a≠3) := ret.saved (x.s+a) (by change x.s ≤ x.s+a; omega)
    (by change x.s+a < x.c.ptr-1; omega) (by change x.s+a≠x.s+3; omega)
  have ok : v 3=1 := by simpa [Budget.flag,paid] using ret.flagReg
  have lhs : v (x.s+5)=(rowAddr (Packet.leftPtr x.w x.a.n) x.a.n l.val : ℤ) := (at_ 5 (by decide) (by decide)).trans (by
    simpa only [link.spill,link.lhs,link.stride,leftBase,rowAddr] using addr.lhs)
  have rhs : v (x.s+6)=(rowAddr (Packet.rightPtr x.w x.a.n x.left.length) x.a.n j.val : ℤ) := (at_ 6 (by decide) (by decide)).trans (by
    simpa only [link.spill,link.rhs,link.stride,rightBase,rowAddr] using addr.rhs)
  have mark (a : ℕ) : (v.update 244 x.s) (x.s+a)=v (x.s+a) := by simp [Finsupp.update_apply,show x.s+a≠244 by omega]
  have fix (slot value : ℕ) (mem : (slot,value) ∈ d.fields) := after.backing.slots _ mem
  have args : Report.Slots (v.update 244 x.s) x.s x.a.n (rowAddr (Packet.leftPtr x.w x.a.n) x.a.n l.val)
      (rowAddr (Packet.rightPtr x.w x.a.n x.left.length) x.a.n j.val) x.areas.incumbent x.areas.template x.c.ptr :=
    ⟨by simp [Machine.spill],(mark 5).trans lhs,(mark 6).trans rhs,(mark 1).trans after.wallet.incumbent,(mark 2).trans after.wallet.sizeReg,
      (mark 37).trans (fix 37 _ (by simp [Catalog.fields])),(mark 7).trans (fix 7 _ (by simp [Catalog.fields])),(mark 0).trans after.wallet.child⟩
  obtain ⟨u,t,run,bill,frame,post⟩ := priced_report s own ad cand spec x.a x.w x.grid x.center x.left x.right x.original b l j v
    x.areas.template x.areas.incumbent (credit-x.fee) hc.1.2.1.1 (update_width hc words b valid l j) size hc.1.2.2 after.wallet ok
    ((at_ 4 (by decide) (by decide)).trans phase) args after.prefix_ tmp.le fit.incumbent
    (by change x.areas.incumbent+2*x.a.n+2*x.a.n ≤ x.c.ptr-1; omega) fit.parent
  have saved (a : ℕ) (lt : a < 44) (ne : a≠3) : u (x.s+a)=m (x.s+a) :=
    (post.saved _ (by change x.s ≤ x.s+a; omega) (by change x.s+a < x.c.ptr-1; omega) (by omega)).trans (at_ a lt ne)
  have wp (a : ℕ) (lt : a ≤ 3) := post.saved (x.s+a) (by change x.s ≤ x.s+a; omega) (by change x.s+a < x.c.ptr-1; omega) (by omega)
  have newWallet : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) (credit-x.fee) u :=
    ⟨post.base,post.br,post.top,post.packet,(by change u x.s=_; exact (wp 0 (by decide)).trans after.wallet.child),
      (wp 1 (by decide)).trans after.wallet.incumbent,(wp 2 (by decide)).trans after.wallet.sizeReg,(wp 3 (by decide)).trans after.wallet.balance⟩
  have kept (a : ℕ) (lo : x.s ≤ a) (hi : a < x.c.ptr-1) (ne : a≠x.s+3) (out : a < x.areas.incumbent ∨ x.areas.incumbent+4*x.a.n ≤ a) :
      u a=m a := (post.saved a lo hi out).trans (ret.saved a lo hi ne)
  have live := h.updated fit newWallet post.prep kept
  have buf := d.buffer_room fit
  have table := heap.parked (fun a bound off => link.spill.symm ▸ saved a bound off) (fun a lo hi => by
    rw [link.records] at lo; exact kept a (by omega) (hi.trans_le link.upper) (by omega) (by omega))
  change t ≤ (84+60*rowBits x.a x.grid)*x.a.n+45+updateCost x.a b diff at bill
  exact ⟨u,_,ask.seq run,by omega,f.trans frame,live,table,(saved 20 (by decide) (by decide)).trans next,post.status,
    (saved 4 (by decide) (by decide)).trans phase,(saved 24 (by decide) (by decide)).trans (link.spill ▸ ticket.row),
    (saved 25 (by decide) (by decide)).trans (link.spill ▸ ticket.pos)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
