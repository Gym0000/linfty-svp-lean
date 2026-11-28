import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Setup

/-! # A paid report pair: guard, report with update call, dispatch -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination Moments Main.Impl.Merge
open private Report.append_stored from LinftySVP.Layered.Impl.Terminal.Report
open Main.Impl.Terminal.Execution Main.Impl.Terminal.Termination.ScanPacket Directory Directory.ModelGroups Seek

/-- `priced_reportP` with the occurrence identifiers chosen per entry. -/
theorem priced_reportV {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x)
    (F : HProp) (J : Journal x.a.n) (space : J.rows.length < s.prices.slots x.a)
    (best : Candidate x.a.B) (inc : incumbent x.a best)
    (diff : Vec x.a.n) (wb : WordBound x.a (wordsV diff))
    (wide : (Main.Request.update best diff).widthOK) (left : ℕ)
    {ι : Type} (Pre : ι → Memory → Prop)
    (hpre : ∀ k m, Pre k m → ∃ (i : (OccurrenceList.ofList x.left).ID) (j : (OccurrenceList.ofList x.right).ID),
      (OccurrenceList.ofList x.left).value i - (OccurrenceList.ofList x.right).value j = diff ∧
      ReportIn s.prices x F J best i j left m) :
    PSim (s.prices.window x.a) L (lowered (livePart s)) Pre (fun _ => reportCost s.prices x) (fun _ => 0)
      (fun _ m u => Owns x.w (journalRep s.prices x.a (J.push x.a.B diff) ∗
          (IsArray x.w.hi (s.prices.handle x.a) ∗ F)) u ∧
        Commit x.a x.w x.req x.areas.template x.areas.incumbent (Model.update best diff) m u) := by
  have sz := c.sized
  have fit := c.fits
  have hc := c.available
  have above := x.w.above
  have low : x.w.ptr < x.s := fit.pre
  have tmp := fit.head
  have lay := fit.incumbent
  have room := fit.spill_limit
  have split := fit.split
  have par := fit.parent
  have broom := x.budget_room sz
  have reg3 : Main.ctl < (s.prices.window x.a).hi := by
    have := c.hiG; have := fit.low; show 256 < (s.prices.window x.a).hi; omega
  have one_le : 1 ≤ (s.prices.window x.a).hi := by
    have h := reg3; rw [show Main.ctl = 256 from rfl] at h; omega
  have chain := fit.copy; have chain2 := fit.masks; have chain3 := fit.counts
  have chain4 := fit.links; have chain5 := fit.tableEnd
  -- the report text, deterministic
  let mid : ι → Memory → Memory → Prop := fun k m t =>
    Pre k m ∧ SameOutside (pairWrites x.areas.incumbent x.a.n) m t ∧
      UpdatePre s.prices x.a x.w F x.req J best diff x.areas.template x.areas.incumbent left t ∧ t 3 = 1
  have s1 : PSim (s.prices.window x.a) L (lowered terminalReport) Pre (fun _ => (84+60*rowBits x.a x.grid)*x.a.n+43)
      (fun _ => 0) mid := by
    refine PSim.ofPath ((84+60*rowBits x.a x.grid)*x.a.n+43) fun k m hm => ?_
    obtain ⟨i,j,hd,own,wallet,live,phase,slots,prefix_⟩ := hpre k m hm
    subst hd
    obtain ⟨t,n,report,b,world,data,ptr,src,words,go,tag⟩ := Report.paid_path c.math best hc.1.2.1.1 i j sz
      wallet.packet wallet.base phase slots prefix_ rfl tmp.le lay (by omega) par
    obtain ⟨t',_,check,_,narrow,_,_,_,_,_,_⟩ := paid_pair best hc.1.2.2 i j sz wallet.packet wallet.base phase
      slots prefix_ rfl tmp.le lay (by omega) par
    have eq := Main.Impl.ReduceBasis.ArrayKernel.uniqueMemory report check
    have f : SameOutside (pairWrites x.areas.incumbent x.a.n) m t := eq.symm ▸ narrow
    have keep (q : ℕ) (hi : 256 < q) (away : q < x.areas.incumbent+2*x.a.n ∨ x.areas.incumbent+4*x.a.n ≤ q) :
        t q = m q := f q (by
      simp only [pairWrites,Report.headerWrites,Difference.writes,Finset.mem_union,Finset.mem_Ico,not_or]
      exact ⟨by omega,Difference.scratch_high hi,by omega⟩)
    have orig : Packet.Stored t x.w.ptr ((x.req.payload.length : ℤ)::x.req.payload) := by
      intro q hq
      have tail : x.w.ptr+q < x.s := by
        dsimp [ScanPacket.s,Frame.spill]; simp only [List.length_cons] at hq; omega
      exact (keep _ (by omega) (by omega)).trans (wallet.packet q hq)
    have reg (q : ℕ) (lo : q ≤ 2) : t q = m q := f q (by
      have small : q ∉ Difference.scratch := by interval_cases q <;> decide
      simp [pairWrites,Report.headerWrites,Difference.writes,small,Finset.mem_Ico]; omega)
    have old (q : ℕ) (lo : q ≤ 3) := keep (x.s+q) (by omega) (by omega)
    have now : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) left t :=
      ⟨(reg 0 (by decide)).trans wallet.base,(reg 1 (by decide)).trans wallet.breakReg,
        (reg 2 (by decide)).trans wallet.top,orig,(keep x.s (by omega) (by omega)).trans wallet.child,
        (old 1 (by decide)).trans wallet.incumbent,(old 2 (by decide)).trans wallet.sizeReg,
        (old 3 (by decide)).trans wallet.balance⟩
    refine ⟨t,n,enlarge (by have := c.hiG; omega) c.wdG report,b,by simpa using b,hm,f,
      ⟨own.step world,now,ptr,src,words,data⟩,go⟩
  -- the update call under the second live test
  have count : (Main.Request.update best diff).payload.length = 2+2*x.a.n*x.a.n+4*x.a.n :=
    update_payload_length x.a best diff
  have upd := update_callP s c.update (p := x.req) rfl sz (c.hiG) c.wdG c.rootHi c.rootW c.limit F J space
    best inc diff wb wide x.areas.template x.areas.incumbent left (by change x.s+3 < _; omega)
    (by change x.areas.incumbent+2*x.a.n ≤ x.c.ptr-1; omega) (by omega)
    (by change x.areas.template+(Main.Request.update best diff).payload.length ≤ x.c.ptr-1
        rw [count]; rw [basis_length] at lay; omega)
    (ι := ι × Memory) (fun km t => mid km.1 km.2 t) (fun _ _ h => h.2.2.1)
  have inner := PSim.ifTrue (r := (3 : Fin 256)) (z := .skip) (fun _ t h => by
      change 0 < t 3; rw [h.2.2.2]; decide) reg3
    (fun _ t h => by change bits (t 3) ≤ _; rw [h.2.2.2]; exact Rank.address_word (s.prices.window x.a) one_le) upd
  have both := PSim.seq (K := fun _ => (84+60*rowBits x.a x.grid)*x.a.n+43+(1+updateFee x.a
    (s.prices.callback.atInput x.a))) (post := fun _ m u => Owns x.w (journalRep s.prices x.a (J.push x.a.B diff) ∗
          (IsArray x.w.hi (s.prices.handle x.a) ∗ F)) u ∧
        Commit x.a x.w x.req x.areas.template x.areas.incumbent (Model.update best diff) m u)
    s1 inner (fun k m t hm ht => ⟨(k,m),ht,by simp,?_⟩)
  · have outer := PSim.ifTrue (r := (3 : Fin 256)) (z := .skip) (x := .seq terminalReport
      (Main.Image.whenLive (updateInvoke s))) (fun _ t h => by
        obtain ⟨_,_,_,hr⟩ := hpre _ _ h
        change 0 < t 3; rw [hr.live]; decide) reg3
      (fun _ t h => by
        obtain ⟨_,_,_,hr⟩ := hpre _ _ h
        change bits (t 3) ≤ _; rw [hr.live]; exact Rank.address_word (s.prices.window x.a) one_le) both
    exact outer
  · rintro u ⟨own,ret⟩
    obtain ⟨hm,f,⟨_,_,_,_,_,_⟩,_⟩ := ht
    obtain ⟨_,_,_,_,wallet,_,_,_,prefix_⟩ := hpre k m hm
    have keep (q : ℕ) (hi : 256 < q) (away : q < x.areas.incumbent+2*x.a.n ∨ x.areas.incumbent+4*x.a.n ≤ q) :
        t q = m q := f q (by
      simp only [pairWrites,Report.headerWrites,Difference.writes,Finset.mem_union,Finset.mem_Ico,not_or]
      exact ⟨by omega,Difference.scratch_high hi,by omega⟩)
    have len := vector_length (Model.update best diff).val
    have saved (q : ℕ) (lo : x.s ≤ q) (hi : q < x.c.ptr-1)
        (away : q < x.areas.incumbent ∨ x.areas.incumbent+4*x.a.n ≤ q) : u q = m q :=
      (ret.saved q lo hi (by rw [len]; omega)).trans (keep q (by omega) (by omega))
    have front := Packet.left (xs := [1]++wordsB x.a.B) (ys := wordsV best.val) prefix_
    have eqn : x.areas.template+([1]++wordsB x.a.B).length = x.areas.incumbent := by
      rw [List.length_append,List.length_singleton,lay]; omega
    have pre : Packet.Stored u x.areas.template ([1]++wordsB x.a.B) := fun q hq =>
      (saved _ (by omega) (by omega) (by omega)).trans (front q hq)
    exact ⟨own,⟨Report.append_stored pre (eqn.symm ▸ ret.incumbent),ret.input,saved,ret.parent,
      ret.breakReg,ret.top,ret.flag,ret.success⟩⟩

theorem pair_view {s : Image} {x : ScanPacket} {d : Catalog x} {F : HProp} {p : Vec x.a.n × Vec x.a.n}
    {rest : List (Events.Event x.a.n)} {b : Candidate x.a.B} {cash : ℕ} {J : Journal x.a.n}
    {mode : State x} {m : Memory} (h : Head s x d F (.report p :: rest) b cash J mode m) :
    ∃ (g : View x) (i k : ℕ) (hi : i < g.lefts.length) (j : Fin x.right.length) (gs : List (Gr x)),
      mode = .pair g i k hi j gs ∧ p = ((L x).value g.lefts[i],(R x).value j) ∧
      rest = tailEvents x (g.pairsFrom i (k+1)) gs ∧ Attached d g ∧ g.Heap m ∧ m (x.s+20) = g.stop ∧
      g.Ticket i k m ∧ Addresses g.tables.spill (g.lhs+g.lefts[i].val*g.stride) (g.rhs+j.val*g.stride) m ∧
      k+1 ≤ g.maxRank ∧ gs.Sublist (groupsOf x) ∧ d.stream.drop g.stop = flatten x gs := by
  rcases events_cases mode with ⟨rfl,he⟩|⟨_,_,_,_,_,rfl,he⟩|⟨g,i,k,hi,j,gs,_,_,rfl,_⟩
  · rw [h.events] at he; cases he
  · rw [h.events] at he; cases he
  · have ev := h.events
    simp only [State.events,tailEvents,List.map_cons,List.cons_append,rep,List.cons.injEq,
      Events.Event.report.injEq] at ev
    obtain ⟨a,heap,next,ticket,addr,bound,sub,loc⟩ := h.at_
    exact ⟨g,i,k,hi,j,gs,rfl,ev.1.symm,by rw [← ev.2]; rfl,a,heap,next,ticket,addr,bound,sub,loc⟩

theorem potential_le {x : ScanPacket} {d : Catalog x} {g : View x} (a : Attached d g) (i k : ℕ) :
    g.potential i k ≤ x.total*(x.total+1) := by
  have h := a.stop; change g.first+g.lefts.length+g.rights.length ≤ x.total at h
  have b1 : g.lefts.length*(g.rights.length+1) ≤ x.total*(x.total+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold GroupView.potential
  split
  · have : (g.lefts.length-i)*(g.rights.length+1) ≤ g.lefts.length*(g.rights.length+1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  · have : g.lefts.length ≤ g.lefts.length*(g.rights.length+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem pair_budget {s : Image} (paid : Covers s.prices need) {x : ScanPacket}
    (reach : TerminalAt s.base.image.reduction x.a x.grid x.center x.left x.right)
    (spec : ReductionSpec s.base.image.reduction) (b : Candidate x.a.B) (diff : Vec x.a.n) :
    3+(27+guardCost+(reportCost s.prices x+(152+GroupView.rowCost x.a.n)))+3 ≤
      2*x.fee+3*s.prices.callback.atInput x.a := by
  have hb := report_budget spec reach b diff
  have hg := Terminal.report_glue_paid (s := s) paid reach
  unfold reportCost updateFee
  have e1 : enterOps = 1 := rfl
  have e2 : leaveOps = 12 := rfl
  rw [e1,e2]
  nlinarith

theorem body_pair {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x) (d : Catalog x)
    (F : HProp) (p : Vec x.a.n × Vec x.a.n) (rest : List (Events.Event x.a.n)) (b : Candidate x.a.B)
    (cash : ℕ) (J : Journal x.a.n) (paid : x.fee ≤ cash) :
    PSim (s.prices.window x.a) L (lowered (loopBody s)) (Head s x d F (.report p :: rest) b cash J)
      (fun mode => 27+guardCost+(reportCost s.prices x+(mode.credit+(152+GroupView.rowCost x.a.n))))
      (minCredit d (strip rest) (Model.update b (p.1-p.2)))
      (fun _ _ u => Next s x d F (strip rest) (Model.update b (p.1-p.2)) (cash-x.fee)
        (J.push x.a.B (p.1-p.2)) u) := by
  by_cases cw : cash ≤ Wcap x.a.n x.a.S
  swap
  · exact PSim.of_false fun mode m h => cw h.live.cap
  by_cases ne : ∃ mode m, Head s x d F (.report p :: rest) b cash J mode m
  swap
  · exact PSim.of_false fun mode m h => ne ⟨mode,m,h⟩
  obtain ⟨mode0,m0,h0⟩ := ne
  have inc := h0.inc
  obtain ⟨g0,i0,k0,hi0,j0,_,_,hp0,_⟩ := pair_view h0
  let diff := p.1-p.2
  have hd0 : (Directory.ModelGroups.L x).value g0.lefts[i0] - (Directory.ModelGroups.R x).value j0 = diff := by
    show _ = p.1-p.2; rw [hp0]
  have wb : WordBound x.a (wordsV diff) := hd0 ▸ Terminal.report_width (s := s) c.available.1.2.1.1 _ j0
  have wide : (Main.Request.update b diff).widthOK := hd0 ▸ update_width c.available c.reportWords b inc _ j0
  have fit := c.fits
  have gap := fit.spill_limit; have low := fit.low; have split := fit.split; have top := fit.parent
  have tmp := fit.head
  have broom := x.budget_room c.sized
  have pos := x.fee_positive
  have space : J.rows.length < s.prices.slots x.a := by have := h0.rows; omega
  let R := frameOf s x F J
  have q := priced_queryP c R true cash x.fee (fee_affordable x) cw (Head s x d F (.report p :: rest) b cash J) (by
    intro mode m h
    obtain ⟨g,i,k,hi,j,gs,rfl,_,_,a,_,_,_,addr,_⟩ := pair_view h
    have rate := h.live.backing.slots (8,x.fee) (by simp [Catalog.fields])
    exact ⟨h.own,h.live.wallet,h.live.cap,addr.active,by simp only [if_true]; simpa only [a.spill] using addr.phase,
      fun _ => rate,fun e => absurd e (by decide)⟩)
  -- the report with its update call
  let Pre2 : State x × Memory → Memory → Prop := fun im t => Head s x d F (.report p :: rest) b cash J im.1 im.2 ∧
    Owns x.w R t ∧ Budget.ReturnState x.req x.w x.c x.areas.incumbent (2*x.a.n) cash x.fee im.2 t
  have live := priced_reportV c F J space b inc diff wb wide (cash-x.fee) Pre2 (by
    rintro ⟨mode,m⟩ t ⟨h,own,ret⟩
    obtain ⟨g,i,k,hi,j,gs,rfl,hp,_,link,heap,next,ticket,addr,_⟩ := pair_view h
    have after := h.live.guard fit ret
    have phase : m (x.s+4) = 2 := by simpa only [link.spill] using addr.phase
    have at_ (a : ℕ) (lt : a < 44) (ne : a≠3) := ret.saved (x.s+a) (by change x.s ≤ x.s+a; omega)
      (by change x.s+a < x.c.ptr-1; omega) (by change x.s+a≠x.s+3; omega)
    have ok : t 3 = 1 := by simpa [Budget.flag,paid] using ret.flagReg
    have lhs : t (x.s+5) = (rowAddr (Packet.leftPtr x.w x.a.n) x.a.n g.lefts[i].val : ℤ) :=
      (at_ 5 (by decide) (by decide)).trans (by
        simpa only [link.spill,link.lhs,link.stride,leftBase,rowAddr] using addr.lhs)
    have rhs : t (x.s+6) = (rowAddr (Packet.rightPtr x.w x.a.n x.left.length) x.a.n j.val : ℤ) :=
      (at_ 6 (by decide) (by decide)).trans (by
        simpa only [link.spill,link.rhs,link.stride,rightBase,rowAddr] using addr.rhs)
    have mark (a : ℕ) : (t.update 244 x.s) (x.s+a) = t (x.s+a) := by
      simp [Finsupp.update_apply,show x.s+a≠244 by omega]
    have fix (slot value : ℕ) (mem : (slot,value) ∈ d.fields) := after.backing.slots _ mem
    have args : Report.Slots (t.update 244 x.s) x.s x.a.n (rowAddr (Packet.leftPtr x.w x.a.n) x.a.n g.lefts[i].val)
        (rowAddr (Packet.rightPtr x.w x.a.n x.left.length) x.a.n j.val) x.areas.incumbent x.areas.template x.c.ptr :=
      ⟨by simp [Main.Impl.Terminal.Machine.spill],(mark 5).trans lhs,(mark 6).trans rhs,(mark 1).trans after.wallet.incumbent,
        (mark 2).trans after.wallet.sizeReg,(mark 37).trans (fix 37 _ (by simp [Catalog.fields])),
        (mark 7).trans (fix 7 _ (by simp [Catalog.fields])),(mark 0).trans after.wallet.child⟩
    exact ⟨g.lefts[i],j,by show _ = p.1-p.2; rw [hp],own,after.wallet,ok,(at_ 4 (by decide) (by decide)).trans phase,args,
      after.prefix_⟩)
  -- the dispatch
  let R' := frameOf s x F (J.push x.a.B diff)
  let Pre3 : (State x × Memory) × Memory → Memory → Prop := fun imt u =>
    Pre2 imt.1 imt.2 ∧ Owns x.w R' u ∧
      Commit x.a x.w x.req x.areas.template x.areas.incumbent (Model.update b diff) imt.2 u
  have nx : PSim (s.prices.window x.a) L (lowered terminalNext) Pre3
      (fun imt => imt.1.1.credit+(152+GroupView.rowCost x.a.n)) (minCredit d (strip rest) (Model.update b diff))
      (fun _ _ u => Next s x d F (strip rest) (Model.update b diff) (cash-x.fee) (J.push x.a.B diff) u) := by
    refine PSim.ofPath (x.total*(x.total+1)*GroupView.rowCost x.a.n+reservation x (groupsOf x)+
      (152+GroupView.rowCost x.a.n)) fun imt u ⟨⟨h,_,ret⟩,ownU,post⟩ => ?_
    set m := imt.1.2
    set t := imt.2
    obtain ⟨g,i,k,hi,j,gs,hmode,hp,hrest,link,heap,next,ticket,addr,bound,sub,loc⟩ := pair_view h
    have after := h.live.guard fit ret
    have phase : m (x.s+4) = 2 := by simpa only [link.spill] using addr.phase
    have at_ (a : ℕ) (lt : a < 44) (ne : a≠3) := ret.saved (x.s+a) (by change x.s ≤ x.s+a; omega)
      (by change x.s+a < x.c.ptr-1; omega) (by change x.s+a≠x.s+3; omega)
    have saved (a : ℕ) (lt : a < 44) (ne : a≠3) : u (x.s+a) = m (x.s+a) :=
      (post.saved _ (by change x.s ≤ x.s+a; omega) (by change x.s+a < x.c.ptr-1; omega) (by omega)).trans
        (at_ a lt ne)
    have wp (a : ℕ) (lt : a ≤ 3) := post.saved (x.s+a) (by change x.s ≤ x.s+a; omega)
      (by change x.s+a < x.c.ptr-1; omega) (by omega)
    have newWallet : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) (cash-x.fee) u :=
      ⟨post.base,post.br,post.top,post.packet,(by change u x.s = _; exact (wp 0 (by decide)).trans after.wallet.child),
        (wp 1 (by decide)).trans after.wallet.incumbent,(wp 2 (by decide)).trans after.wallet.sizeReg,
        (wp 3 (by decide)).trans after.wallet.balance⟩
    have kept (a : ℕ) (lo : x.s ≤ a) (hi : a < x.c.ptr-1) (ne : a≠x.s+3)
        (out : a < x.areas.incumbent ∨ x.areas.incumbent+4*x.a.n ≤ a) : u a = m a :=
      (post.saved a lo hi out).trans (ret.saved a lo hi ne)
    have liveU := h.live.updated fit newWallet post.prep kept
    have buf := d.buffer_room fit
    have table := heap.parked (fun a bound off => link.spill.symm ▸ saved a bound off) (fun a lo hi => by
      rw [link.records] at lo; exact kept a (by omega) (hi.trans_le link.upper) (by omega) (by omega))
    obtain ⟨u',j',mode',closed,go,fr,post',atNext,remain,bill⟩ := checked_dispatch g true (i := i) (k := k)
      c.available.1.2.1 c.available.1.2.2 c.sized link fit liveU table ((saved 20 (by decide) (by decide)).trans next)
      post.status ((saved 4 (by decide) (by decide)).trans phase)
      (fun _ => ⟨hi.le,bound,(saved 24 (by decide) (by decide)).trans (link.spill ▸ ticket.row),
        (saved 25 (by decide) (by decide)).trans (link.spill ▸ ticket.pos)⟩) gs sub loc
    change tailEvents x (g.pairsFrom i (k+1)) gs = _ at remain
    change j'+mode'.credit ≤ g.potential i (k+1)*GroupView.rowCost x.a.n+reservation x gs+61+
      GroupView.rowCost x.a.n+91 at bill
    have ev : mode'.events = strip rest := by rw [hrest, remain]; exact (strip_events mode' closed).1.symm
    have mc := minCredit_le (d := d) (b := Model.update b diff) ev atNext
    have cr : imt.1.1.credit = g.potential i (k+1)*GroupView.rowCost x.a.n+reservation x gs := by
      rw [hmode]; rfl
    have pl := Nat.mul_le_mul_right (GroupView.rowCost x.a.n) (potential_le link i (k+1))
    have rs := reservation_sublist x sub
    refine ⟨u',j',enlarge (by have := c.hiG; omega) c.wdG go,by omega,by rw [cr]; omega,
      ⟨⟨mode',ev,atNext⟩,post',ownU.step fr⟩⟩
  have tailPart := PSim.seq (K := fun im => reportCost s.prices x+(im.1.credit+(152+GroupView.rowCost x.a.n)))
    live nx fun im t u ht hu => ⟨(im,t),⟨ht,hu⟩,by simp,fun w hw => hw⟩
  have body := PSim.seq (K := fun mode => 27+guardCost+(reportCost s.prices x+(mode.credit+(152+GroupView.rowCost x.a.n))))
    q tailPart fun mode m t hm ht => ⟨(mode,m),⟨hm,ht⟩,by simp,fun w hw => hw⟩
  rw [loopBody_lowered]
  exact body.assoc

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
