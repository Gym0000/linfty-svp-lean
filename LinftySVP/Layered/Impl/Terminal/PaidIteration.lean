import LinftySVP.Layered.Impl.Terminal.LoopBudget

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Moments Seek

theorem pair_step (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (cand : s.part .candidate=Candidate.code) (r : Reduction) (sm : SmallSolution s.cutoff.value) (x : ScanPacket)
    (hc : s.available r x.req x.w) (sz : sized x.w x.a 8 x.req.payload) (fit : x.Fits) {d : Catalog x} {m : Memory}
    {b : Candidate x.a.B} {credit : ℕ} (v : LiveData d b credit m) (pending : Pending d m) :
    ∃ u j, FuelPath (firstBody s) m u j ∧ j ≤ x.loopFuel ∧ Decision d (credit-x.fee) u := by
  obtain ⟨g,linked,heap,nxt,i,k,hi,j,ticket,_,pair,bound⟩ := pending
  let l := g.lefts[i]
  let diff := (OccurrenceList.ofList x.left).value l - (OccurrenceList.ofList x.right).value j
  have active := pair.active
  have phase : m (x.s+4)=2 := by simpa only [linked.spill] using pair.phase
  have rate : m (x.s+8)=(x.fee : ℤ) := v.backing.slots (8,x.fee) (by simp [Catalog.fields])
  by_cases paid : x.fee ≤ credit
  · have low := fit.low; have ⟨room,cap,order⟩ := fit.spill_limit; have split := fit.split; have tmp := fit.head
    have buf := d.buffer_room fit
    have mark (a : ℕ) : (m.update 244 x.s) (x.s+a)=m (x.s+a) := by simp [Finsupp.update_apply,show x.s+a≠244 by omega]
    have fixed (slot value : ℕ) (mem : (slot,value) ∈ d.fields) := v.backing.slots _ mem
    have lhs : m (x.s+5)=(rowAddr (Packet.leftPtr x.w x.a.n) x.a.n l.val : ℤ) := by
      simpa only [linked.spill,linked.lhs,linked.stride,leftBase,rowAddr] using pair.lhs
    have rhs : m (x.s+6)=(rowAddr (Packet.rightPtr x.w x.a.n x.left.length) x.a.n j.val : ℤ) := by
      simpa only [linked.spill,linked.rhs,linked.stride,rightBase,rowAddr] using pair.rhs
    have args : Report.Slots (m.update 244 x.s) x.s x.a.n (rowAddr (Packet.leftPtr x.w x.a.n) x.a.n l.val)
        (rowAddr (Packet.rightPtr x.w x.a.n x.left.length) x.a.n j.val) x.areas.incumbent x.areas.template x.c.ptr :=
      ⟨by simp [Machine.spill],(mark 5).trans lhs,(mark 6).trans rhs,(mark 1).trans v.wallet.incumbent,
        (mark 2).trans v.wallet.sizeReg,(mark 37).trans (fixed 37 _ (by simp [Catalog.fields])),
        (mark 7).trans (fixed 7 _ (by simp [Catalog.fields])),(mark 0).trans v.wallet.child⟩
    obtain ⟨t,k₁,pay,b₁,wallet,pre,ok,keep⟩ := report_iteration s own ad gd cand r sm x.a x.w x.grid x.center x.left x.right
      x.original b l j m x.areas.template x.areas.incumbent credit x.fee hc sz v.wallet active phase rate paid v.cap args v.prefix_
      tmp.le fit.incumbent (by change x.areas.incumbent+2*x.a.n+2*x.a.n ≤ x.c.ptr-1; omega) fit.parent
    have hnew : LiveData d (Model.update b diff) (credit-x.fee) t := v.updated fit wallet pre keep
    have save (a : ℕ) (small : a < 44) (off : a≠3) : t (x.s+a)=m (x.s+a) :=
      keep (x.s+a) (by change x.s ≤ x.s+a; omega) (by change x.s+a < x.c.ptr-1; omega) (by change x.s+a≠x.s+3; omega) (by omega)
    have newHeap : g.Heap t := heap.parked (fun a small off => by rw [linked.spill]; exact save a small off)
      (fun p lo ht => by
        rw [linked.records] at lo
        exact keep p (by change x.s ≤ p; omega) (ht.trans_le linked.upper) (by change p≠x.s+3; omega) (by omega))
    have row : m (x.s+24)=((g.first+i : ℕ):ℤ) := by simpa only [linked.spill] using ticket.row
    obtain ⟨u,k₂,go,b₂,out⟩ := after_next g true linked fit hnew newHeap ((save 20 (by decide) (by decide)).trans nxt) ok
      ((save 4 (by decide) (by decide)).trans phase) (fun _ => ⟨hi.le,bound,(save 24 (by decide) (by decide)).trans row,
        (save 25 (by decide) (by decide)).trans (by simpa only [linked.spill] using ticket.pos)⟩)
    exact ⟨u,_,report_body_join s own pay go,by unfold loopFuel; omega,out⟩
  · exact short s own ad gd r sm x hc sz fit v true x.fee_affordable (by omega) active phase (fun _ => rate) (by intro h; cases h)

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
