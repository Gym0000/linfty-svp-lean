import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Loop

/-! # A paid group setup: guard, exact build and dispatch

The next cursor is only determined by the returned memory. The body's
potential is the least credit of a cursor that the returned memory carries;
the build and dispatch are paid from the group fee and the setup credit. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds
open LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination Main.Impl.Terminal.Execution
open Main.Impl.Terminal.Termination.ScanPacket Moments Directory Directory.ModelGroups Seek

/-- The least credit of a cursor with events `E` carried by `m`. -/
def minCredit {x : ScanPacket} (d : Catalog x) (E : List (Events.Event x.a.n)) (b : Candidate x.a.B)
    (m : Memory) : ℕ :=
  sInf {c | ∃ mode : State x, mode.events = E ∧ mode.atMem d b m ∧ mode.credit = c}

theorem minCredit_le {x : ScanPacket} {d : Catalog x} {E b m} {mode : State x} (he : mode.events = E)
    (ha : mode.atMem d b m) : minCredit d E b m ≤ mode.credit :=
  Nat.sInf_le ⟨mode,he,ha,rfl⟩

theorem minCredit_spec {x : ScanPacket} {d : Catalog x} {E b m} {mode : State x} (he : mode.events = E)
    (ha : mode.atMem d b m) : ∃ mode' : State x, mode'.events = E ∧ mode'.atMem d b m ∧
      mode'.credit = minCredit d E b m := by
  obtain ⟨mode',h1,h2,h3⟩ := Nat.sInf_mem (s := {c | ∃ mode : State x, mode.events = E ∧
    mode.atMem d b m ∧ mode.credit = c}) ⟨_,mode,he,ha,rfl⟩
  exact ⟨mode',h1,h2,h3⟩

theorem reservation_sublist (x : ScanPacket) {gs hs : List (Gr x)} (h : gs.Sublist hs) :
    reservation x gs ≤ reservation x hs :=
  (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- The body memory after a dispatch: some cursor with the remaining events. -/
def Next (s : Image) (x : ScanPacket) (d : Catalog x) (F : HProp) (E : List (Events.Event x.a.n))
    (b : Candidate x.a.B) (cash : ℕ) (J : Journal x.a.n) (u : Memory) : Prop :=
  (∃ mode : State x, mode.events = E ∧ mode.atMem d b u) ∧ LiveData d b cash u ∧
    Owns x.w (frameOf s x F J) u

/-- Continue the loop from a dispatched body memory with the cheapest cursor. -/
theorem link_next {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x) {d : Catalog x}
    {F : HProp} {E : List (Events.Event x.a.n)} {b : Candidate x.a.B} {cash : ℕ} {J : Journal x.a.n}
    (inc : incumbent x.a b) (rows : J.rows.length+cash ≤ s.prices.slots x.a) {u : Memory}
    (h : Next s x d F E b cash J u) :
    ∃ mode : State x, Head s x d F E b cash J mode (u.update Main.ctl 1) ∧
      mode.credit = minCredit d E b u := by
  obtain ⟨⟨m0,he0,ha0⟩,live,own⟩ := h
  obtain ⟨mode',he,ha,hc⟩ := minCredit_spec he0 ha0
  exact ⟨mode',⟨he,inc,data_control c.fits live,state_control c.fits mode' ha,
    own.step ((SameOutside.refl _ _).update (ctl_owned _) 1),rows⟩,hc⟩

/-- A paid iteration followed by the loop at the next abstract state. -/
theorem tail_paid {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x) {d : Catalog x}
    {F : HProp} {E E' : List (Events.Event x.a.n)} {b b' : Candidate x.a.B} {cash cash' : ℕ}
    {J J' : Journal x.a.n} {Kb : State x → ℕ}
    (body : PSim (s.prices.window x.a) L (lowered (loopBody s)) (Head s x d F E b cash J) Kb
      (minCredit d E' b') (fun _ _ u => Next s x d F E' b' cash' J' u))
    (rest : TailP s L x d F E' b' cash' J')
    (inc' : incumbent x.a b') (rows' : J'.rows.length+cash' ≤ s.prices.slots x.a)
    (on : ∀ mode m, Head s x d F E b cash J mode m → m 4 = 1)
    (cost : ∀ mode m, Head s x d F E b cash J mode m →
      3+Kb mode+(runCost x (s.prices.callback.atInput x.a) E' cash'+3) ≤
        runCost x (s.prices.callback.atInput x.a) E cash+mode.credit+3)
    (final : runBest x E cash b = runBest x E' cash' b')
    (journal : runJournal x E cash J = runJournal x E' cash' J') :
    TailP s L x d F E b cash J := by
  refine PSim.whileMore (r := (4 : Fin 256)) (fun mode m h => by
      change 0 < m 4; rw [on mode m h]; decide) c.reg
    (fun mode m h => by change bits (m 4) ≤ _; rw [on mode m h]
                        exact Main.Impl.Merge.Rank.address_word _ c.one_le)
    body rest ?_
  intro mode m u hm hu
  obtain ⟨mode',hd,hc⟩ := link_next c inc' rows' hu
  refine ⟨mode',hd,?_,fun w hw => ?_⟩
  · have := cost mode m hm; rw [hc]; omega
  · unfold Final at hw ⊢; rw [final,journal]; exact hw

/-- Facts of a setup cursor at the loop head. -/
theorem setup_view {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x) {d : Catalog x}
    (masks : ∀ i, (d.masks i).val = Occurrences.mask x i) {F : HProp} {k : ℕ}
    {rest : List (Events.Event x.a.n)} {b : Candidate x.a.B} {cash : ℕ} {J : Journal x.a.n}
    {mode : State x} {m : Memory} (h : Head s x d F (.setup k :: rest) b cash J mode m) :
    ∃ first gr gs, mode = .setup first gr gs ∧ (gr::gs).Sublist (groupsOf x) ∧
      d.stream.drop first = flatten x (gr::gs) ∧ Ready x gr first m ∧ k = groupFee x gr ∧
      m (x.s+27) = (k : ℤ) ∧ ∃ g : View x, Attached d g ∧ g.Inputs m ∧ Represents x g gr ∧
        m (x.s+20) = g.stop ∧ d.stream.drop g.stop = flatten x gs ∧
        rest = tailEvents x (g.pairsFrom 0 0) gs := by
  rcases events_cases mode with ⟨rfl,he⟩|⟨first,gr,gs,_,_,rfl,_⟩|⟨_,_,_,_,_,_,_,_,rfl,he⟩
  · rw [h.events] at he; cases he
  · obtain ⟨sub,loc,ready⟩ := h.at_
    have mem := sub.subset List.mem_cons_self
    obtain ⟨g,a,inputs,rep,next,_,_,after⟩ := reflected_group d h.live c.fits masks first gr gs sub loc ready
    have before := group_events gr gs first g rep
    rw [h.events] at before
    simp only [List.cons.injEq, Events.Event.setup.injEq] at before
    have kf : k = groupFee x gr := before.1
    have cell : m (x.s+27) = (k : ℤ) := by
      have eq := model_charge x mem
      rw [count_left x mem] at eq
      rw [kf]; exact ready.price.trans (congrArg Int.ofNat eq)
    exact ⟨first,gr,gs,rfl,sub,loc,ready,kf,cell,g,a,inputs,rep,next,after,before.2⟩
  · rw [h.events] at he; cases he

theorem guardCost_val : guardCost = 85 := by decide

theorem body_setup {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x) (d : Catalog x)
    (masks : ∀ i, (d.masks i).val = Occurrences.mask x i) (F : HProp) (k : ℕ)
    (rest : List (Events.Event x.a.n)) (b : Candidate x.a.B) (cash : ℕ) (J : Journal x.a.n)
    (paid : k ≤ cash) :
    PSim (s.prices.window x.a) L (lowered (loopBody s)) (Head s x d F (.setup k :: rest) b cash J)
      (fun mode => 27+guardCost+(k+mode.credit-(30+guardCost))) (minCredit d (strip rest) b)
      (fun _ _ u => Next s x d F (strip rest) b (cash-k) J u) := by
  by_cases cw : cash ≤ Wcap x.a.n x.a.S
  swap
  · exact PSim.of_false fun mode m h => cw h.live.cap
  have fit := c.fits
  have gap := fit.spill_limit; have low := fit.low; have split := fit.split; have top := fit.parent
  have broom := x.budget_room c.sized
  let R := frameOf s x F J
  have q := priced_queryP c R false cash k (paid.trans cw) cw (Head s x d F (.setup k :: rest) b cash J) (by
    intro mode m h
    obtain ⟨first,gr,gs,rfl,_,_,ready,_,cell,_⟩ := setup_view c masks h
    exact ⟨h.own,h.live.wallet,h.live.cap,ready.active,ready.phase,fun e => absurd e (by decide),fun _ => cell⟩)
  have path : PSim (s.prices.window x.a) L (lowered (.seq (livePart s) terminalNext))
      (fun (im : State x × Memory) t => Head s x d F (.setup k :: rest) b cash J im.1 im.2 ∧ Owns x.w R t ∧
        Budget.ReturnState x.req x.w x.c x.areas.incumbent (2*x.a.n) cash k im.2 t)
      (fun im => k+im.1.credit-(30+guardCost)) (minCredit d (strip rest) b)
      (fun _ _ u => Next s x d F (strip rest) b (cash-k) J u) := by
    refine PSim.ofPath (k+reservation x (groupsOf x)) fun im t ⟨h,own,ret⟩ => ?_
    obtain ⟨first,gr,gs,hmode,sub,loc,ready,kf,cell,g,link,seeds,rep,nxt,after,hrest⟩ := setup_view c masks h
    have go : t 3 = 1 := by simpa [Budget.flag,paid] using ret.flagReg
    have saved (j : ℕ) (lo : x.s ≤ j) (hi : j < x.c.ptr-1) (ne : j≠x.s+3) := ret.saved j lo hi ne
    have slot (i : ℕ) (hi : i < 44) (ne : i≠3) := saved (x.s+i) (by omega) (by omega) (by omega)
    have buf := d.buffer_room fit
    have inputs : g.Inputs t := seeds.transport (fun j hj ne => by rw [link.spill]; exact slot j hj ne)
      (fun j base lim => by
        rw [link.records] at base; rw [link.countBase] at lim
        exact saved j (by omega) (by omega) (by omega))
    have phase : im.2 (x.s+4) = 1 := by rw [hmode] at h; exact h.at_.2.2.phase
    obtain ⟨u1,k1,run,b1,g1,state,fields,ok,stage,nxt1⟩ := exact_build (auxImage s) (auxImage_installed s)
      fit (h.live.guard fit ret) link inputs go ((slot 4 (by decide) (by decide)).trans phase)
      ((slot 20 (by decide) (by decide)).trans nxt)
    obtain ⟨u,j,mode',closed,go2,frame,st,atNext,remain,ticks⟩ := checked_dispatch g false (i := 0) (k := 0)
      c.available.1.2.1 c.available.1.2.2 c.sized link fit state fields nxt1 ok stage
      (by intro eq; cases eq) gs ((List.sublist_cons_self ..).trans sub) after
    change tailEvents x (g.pairsFrom 0 0) gs = _ at remain
    change j+mode'.credit ≤ g.potential 0 0*GroupView.rowCost x.a.n+reservation x gs+61+
      GroupView.rowCost x.a.n+91 at ticks
    have price := group_execution_price rep (sub.subset List.mem_cons_self)
    have ev : mode'.events = strip rest := by
      rw [hrest, remain]; exact (strip_events mode' closed).1.symm
    have mc := minCredit_le (d := d) (b := b) ev atNext
    have whole := Steps.seq (steps_livePart run) go2
    have resv := reservation_sublist x sub
    have cr : im.1.credit = (1+(items x gr).length)*scanReserve x.a.n+reservation x gs := by
      rw [hmode]; rfl
    have rhead : reservation x (gr::gs) = (1+(items x gr).length)*(scanReserve x.a.n+21)+reservation x gs := by
      simp [reservation]
    rw [← kf] at price
    refine ⟨u,k1+j,enlarge (by have := c.hiG; omega) c.wdG whole,?_,?_,⟨⟨mode',ev,atNext⟩,st,
      own.step ((g1.trans frame))⟩⟩
    · rw [rhead] at resv; nlinarith
    · rw [cr]; rw [guardCost_val] at price ⊢; omega
  have body := PSim.seq (K := fun mode => 27+guardCost+(k+mode.credit-(30+guardCost))) q path
    fun mode m t hm ht => ⟨(mode,m),⟨hm,ht⟩,by simp,fun u hu => hu⟩
  rw [loopBody_lowered]
  exact body.assoc

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
