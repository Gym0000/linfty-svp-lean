import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Report
import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Equiv

/-! # The terminal loop invariant

The loop state is the legacy cursor `mode` (ghost index), the remaining event
list `E`, the incumbent `b`, the work balance `cash` and the journal `J`.
The charge is the remaining run cost (with three callback fees for each
processed report) plus the cursor credit. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds
open LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination Main.Impl.Terminal.Execution
open Main.Impl.Terminal.Termination.ScanPacket Moments Directory.ModelGroups
open private stopWrites from LinftySVP.Layered.Impl.Terminal.Stop

/-! ### Fragment-equivalent code -/

theorem StopsWithin.congr {ctl : ℕ} {a b : Stmt} {s : State} {law : PMF (ℕ × State)} {B : ℕ}
    (hf : ∀ pc, fragment ctl a pc = fragment ctl b pc) (hs : a.size = b.size)
    (h : StopsWithin ctl a s law B) : StopsWithin ctl b s law B :=
  ⟨h.live,h.within,fun z hz => by rw [← hs]; exact h.return_pc z hz,h.running,
    fun P fuel hp hb => h.correct P fuel (by rwa [hf]) hb⟩

theorem SimP.congr {ctl U L : ℕ} {e : Envelope} {a b : Stmt} {s : State} {K : ℕ} {Φ : Memory → ℕ}
    {post : Memory → Prop} (hf : ∀ pc, fragment ctl a pc = fragment ctl b pc) (hs : a.size = b.size)
    (h : SimP ctl U L e a s K Φ post) : SimP ctl U L e b s K Φ post := by
  obtain ⟨law,⟨B,st⟩,p,t,c⟩ := h
  exact ⟨law,⟨B,StopsWithin.congr hf hs st⟩,p,fun place => t (by rwa [hs]),
    fun prog placed place => c prog (by rwa [hf]) (by rwa [hs])⟩

theorem PSim.congr {w : Window} {L : ℕ} {a b : Stmt} {ι : Type} {Pre : ι → Memory → Prop}
    {K : ι → ℕ} {Φ : Memory → ℕ} {post : ι → Memory → Memory → Prop}
    (hf : ∀ pc, fragment Main.ctl a pc = fragment Main.ctl b pc) (hs : a.size = b.size)
    (h : PSim w L a Pre K Φ post) : PSim w L b Pre K Φ post := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,fun i s hs' live => ?_⟩
  obtain ⟨sim,law,st⟩ := h i s hs' live
  exact ⟨SimP.congr hf hs sim,law,StopsWithin.congr hf hs st⟩

theorem PSim.assoc {w : Window} {L : ℕ} {a b c : Stmt} {ι : Type} {Pre : ι → Memory → Prop}
    {K : ι → ℕ} {Φ : Memory → ℕ} {post : ι → Memory → Memory → Prop}
    (h : PSim w L (.seq (.seq a b) c) Pre K Φ post) : PSim w L (.seq a (.seq b c)) Pre K Φ post :=
  h.congr (fun pc => by simp [List.append_assoc,Stmt.size,Nat.add_assoc])
    (by simp [Stmt.size,Nat.add_assoc])

/-! ### Run of the remaining events -/

section Run
variable (x : ScanPacket) (cb : ℕ)

def runCost : List (Events.Event x.a.n) → ℕ → ℕ
  | [], _ => 0
  | .setup k :: es, cash => if k ≤ cash then k+runCost es (cash-k) else 3
  | .report _ :: es, cash => if x.fee ≤ cash then 2*x.fee+3*cb+runCost es (cash-x.fee) else 2*x.fee+3
  | .close :: es, cash => 3+runCost es cash

def runBest : List (Events.Event x.a.n) → ℕ → Candidate x.a.B → SearchResult x.a.B
  | [], _, b => ⟨b,none⟩
  | .setup k :: es, cash, b => if k ≤ cash then runBest es (cash-k) b else ⟨b,some .work⟩
  | .report p :: es, cash, b => if x.fee ≤ cash then runBest es (cash-x.fee) (applyPair b p)
      else ⟨b,some .work⟩
  | .close :: es, cash, b => runBest es cash b

def runJournal : List (Events.Event x.a.n) → ℕ → Journal x.a.n → Journal x.a.n
  | [], _, J => J
  | .setup k :: es, cash, J => if k ≤ cash then runJournal es (cash-k) J else J
  | .report p :: es, cash, J => if x.fee ≤ cash then runJournal es (cash-x.fee) (J.push x.a.B (p.1-p.2))
      else J
  | .close :: es, cash, J => runJournal es cash J

end Run

def strip {n : ℕ} : List (Events.Event n) → List (Events.Event n)
  | .close :: es => es
  | es => es

def closing {n : ℕ} : List (Events.Event n) → ℕ
  | .close :: _ => 3
  | _ => 0

theorem events_cases {x : ScanPacket} (mode : State x) :
    (mode = .done ∧ mode.events = []) ∨ (∃ first gr gs k rest, mode = .setup first gr gs ∧
      mode.events = .setup k :: rest) ∨ (∃ g i k hi j gs p rest, mode = .pair g i k hi j gs ∧
      mode.events = .report p :: rest) := by
  cases mode with
  | done => exact Or.inl ⟨rfl,rfl⟩
  | setup first gr gs =>
    refine Or.inr (Or.inl ⟨first,gr,gs,Main.Impl.Terminal.setup x.a.n x.fee (Search.Terminal.threshold x.a.n)
      (Search.Terminal.leftIds gr).length (Search.Terminal.rightIds gr).length,
      ((groupPairs (L x) (R x) x.grid.ell (Search.Terminal.threshold x.a.n) gr).map Events.Event.report ++
        [.close]) ++ gs.flatMap (Events.forGroup x),rfl,?_⟩)
    simp [State.events,Events.forGroup]
  | pair g i k hi j gs =>
    refine Or.inr (Or.inr ⟨g,i,k,hi,j,gs,((L x).value g.lefts[i],(R x).value j),
      (g.pairsFrom i (k+1)).map (rep x) ++ Events.Event.close :: gs.flatMap (Events.forGroup x),rfl,?_⟩)
    simp [State.events,tailEvents,rep]

theorem strip_events {x : ScanPacket} (mode : State x) (closed : Bool) :
    strip ((if closed then [Events.Event.close] else [])++mode.events) = mode.events ∧
      closing ((if closed then [Events.Event.close] else [])++mode.events) = (if closed then 3 else 0) := by
  rcases events_cases mode with ⟨_,h⟩|⟨_,_,_,_,_,_,h⟩|⟨_,_,_,_,_,_,_,_,_,h⟩ <;> cases closed <;>
    simp [h,strip,closing]

theorem runCost_close (x : ScanPacket) (cb : ℕ) (es : List (Events.Event x.a.n)) (cash : ℕ) :
    runCost x cb es cash = closing es + runCost x cb (strip es) cash := by
  rcases es with _|⟨e,es⟩
  · rfl
  · cases e <;> simp [strip,closing,runCost]

theorem runBest_close (x : ScanPacket) (es : List (Events.Event x.a.n)) (cash : ℕ) (b : Candidate x.a.B) :
    runBest x es cash b = runBest x (strip es) cash b := by
  rcases es with _|⟨e,es⟩
  · rfl
  · cases e <;> simp [strip,runBest]

theorem runJournal_close (x : ScanPacket) (es : List (Events.Event x.a.n)) (cash : ℕ)
    (J : Journal x.a.n) : runJournal x es cash J = runJournal x (strip es) cash J := by
  rcases es with _|⟨e,es⟩
  · rfl
  · cases e <;> simp [strip,runJournal]

/-! ### Loop head -/

structure Head (s : Image) (x : ScanPacket) (d : Catalog x) (F : HProp) (E : List (Events.Event x.a.n))
    (b : Candidate x.a.B) (cash : ℕ) (J : Journal x.a.n) (mode : State x) (m : Memory) : Prop where
  events : mode.events = E
  inc : incumbent x.a b
  live : LiveData d b cash m
  at_ : mode.atMem d b m
  own : Owns x.w (journalRep s.prices x.a J ∗ (IsArray x.w.hi (s.prices.handle x.a) ∗ F)) m
  rows : J.rows.length+cash ≤ s.prices.slots x.a

def Final (s : Image) (x : ScanPacket) (F : HProp) (E : List (Events.Event x.a.n)) (b : Candidate x.a.B)
    (cash : ℕ) (J : Journal x.a.n) (u : Memory) : Prop :=
  Returned x (runBest x E cash b) u ∧
    Owns x.w (journalRep s.prices x.a (runJournal x E cash J) ∗ (IsArray x.w.hi (s.prices.handle x.a) ∗ F)) u

def TailP (s : Image) (L : ℕ) (x : ScanPacket) (d : Catalog x) (F : HProp)
    (E : List (Events.Event x.a.n)) (b : Candidate x.a.B) (cash : ℕ) (J : Journal x.a.n) : Prop :=
  PSim (s.prices.window x.a) L (lowered (.whilePos 4 (loopBody s))) (Head s x d F E b cash J)
    (fun mode => runCost x (s.prices.callback.atInput x.a) E cash+mode.credit+3) (fun _ => 0)
    (fun _ _ u => Final s x F E b cash J u)

theorem Ctx.reg {s : Image} {L x} (c : Ctx s L x) : Main.ctl < (s.prices.window x.a).hi := by
  have := c.hiG; have := c.fits.low; have := x.budget_room c.sized
  show 256 < _; omega

theorem Ctx.one_le {s : Image} {L x} (c : Ctx s L x) : 1 ≤ (s.prices.window x.a).hi := by
  have h := c.reg; rw [show Main.ctl = 256 from rfl] at h; omega

theorem tail_done {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x) (d : Catalog x)
    (F : HProp) (b : Candidate x.a.B) (cash : ℕ) (J : Journal x.a.n) : TailP s L x d F [] b cash J := by
  have isDone : ∀ mode m, Head s x d F [] b cash J mode m → mode = .done := by
    intro mode m h
    rcases events_cases mode with ⟨e,_⟩|⟨_,_,_,_,_,_,he⟩|⟨_,_,_,_,_,_,_,_,_,he⟩
    · exact e
    · rw [h.events] at he; cases he
    · rw [h.events] at he; cases he
  have zero : ∀ mode m, Head s x d F [] b cash J mode m → m 4 = 0 := by
    intro mode m h
    have hd := isDone mode m h; subst hd
    exact h.at_.1
  refine PSim.whileDone (r := (4 : Fin 256)) (fun mode m h => by
      change ¬0 < m 4; rw [zero mode m h]; decide) c.reg
    (fun mode m h => by change bits (m 4) ≤ _; rw [zero mode m h]; exact Nat.zero_le _) ?_ ?_
  · intro mode m h
    simp [runCost,State.credit]
  · intro mode m h
    have hd := isDone mode m h; subst hd
    refine ⟨?_,h.own.step ((SameOutside.refl _ _).update (ctl_owned _) 1)⟩
    exact returned_control c.fits (show Returned x ⟨b,none⟩ m from ⟨h.inc,h.at_.2⟩)

/-- The loop body text as nested by the lowering. -/
theorem loopBody_lowered (s : Image) : lowered (loopBody s) =
    .seq (lowered terminalQuery) (.seq (lowered (budgetSearch s))
      (lowered (.seq (livePart s) terminalNext))) := rfl

def frameOf (s : Image) (x : ScanPacket) (F : HProp) (J : Journal x.a.n) : HProp :=
  journalRep s.prices x.a J ∗ (IsArray x.w.hi (s.prices.handle x.a) ∗ F)

/-- After a declined guard the loop is left with the work tag. -/
structure Stopped (s : Image) (x : ScanPacket) (F : HProp) (b : Candidate x.a.B) (J : Journal x.a.n)
    (u : Memory) : Prop where
  inc : incumbent x.a b
  off : u 4 = 0
  out : End.Input x.w x.areas.incumbent (wordsV b.val) (-5) u
  own : Owns x.w (frameOf s x F J) u

theorem stopped_done {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x)
    (F : HProp) (b : Candidate x.a.B) (J : Journal x.a.n) :
    PSim (s.prices.window x.a) L (lowered (.whilePos 4 (loopBody s)))
      (fun (_ : Unit) u => Stopped s x F b J u) (fun _ => 3) (fun _ => 0)
      (fun _ _ u => Returned x ⟨b,some .work⟩ u ∧ Owns x.w (frameOf s x F J) u) := by
  have fit := c.fits
  have low := fit.low; have gap := fit.spill_limit.1
  refine PSim.whileDone (r := (4 : Fin 256)) (fun _ m h => by change ¬0 < m 4; rw [h.off]; decide) c.reg
    (fun _ m h => by change bits (m 4) ≤ _; rw [h.off]; exact Nat.zero_le _) (fun _ _ _ => by simp) ?_
  intro _ m h
  exact ⟨⟨h.inc,end_back h.out (by omega)⟩,h.own.step ((SameOutside.refl _ _).update (ctl_owned _) 1)⟩

theorem tail_refused {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x)
    (d : Catalog x) (F : HProp) (E : List (Events.Event x.a.n)) (b : Candidate x.a.B) (cash : ℕ)
    (J : Journal x.a.n) (report : Bool) (fee : ℕ) (fw : fee ≤ Wcap x.a.n x.a.S) (short : cash < fee)
    (cost : ∀ mode m, Head s x d F E b cash J mode m →
      27+guardCost+7+6 ≤ runCost x (s.prices.callback.atInput x.a) E cash+mode.credit+3)
    (final : runBest x E cash b = ⟨b,some .work⟩) (journal : runJournal x E cash J = J)
    (entry : ∀ mode m, Head s x d F E b cash J mode m → m 4 = 1 ∧ m (x.s+4) = (if report then 2 else 1) ∧
      (report = true → m (x.s+8) = fee) ∧ (report = false → m (x.s+27) = fee)) :
    TailP s L x d F E b cash J := by
  by_cases cw : cash ≤ Wcap x.a.n x.a.S
  swap
  · exact PSim.of_false fun mode m h => cw h.live.cap
  have fit := c.fits
  have lower := fit.low; have ⟨room,top,order⟩ := fit.spill_limit; have split := fit.split
  have parent := fit.parent
  have broom := x.budget_room c.sized
  let R := frameOf s x F J
  have q := priced_queryP c R report cash fee fw cw (Head s x d F E b cash J) (by
    intro mode m h
    obtain ⟨on,ph,fc,sc⟩ := entry mode m h
    exact ⟨h.own,h.live.wallet,h.live.cap,on,ph,fc,sc⟩)
  have tail : PSim (s.prices.window x.a) L (lowered (.seq (livePart s) terminalNext))
      (fun (im : State x × Memory) t => Head s x d F E b cash J im.1 im.2 ∧ Owns x.w R t ∧
        Budget.ReturnState x.req x.w x.c x.areas.incumbent (2*x.a.n) cash fee im.2 t)
      (fun _ => 7) (fun _ => 0) (fun _ _ u => Stopped s x F b J u) := by
    refine PSim.ofPath 7 fun im t ⟨h,own,ret⟩ => ?_
    have denied := Nat.not_le_of_lt short
    have tag : t 25 = -5 := by simpa [Budget.status,denied] using ret.statusReg
    have off : t 3 = 0 := by simpa [Budget.flag,denied] using ret.flagReg
    obtain ⟨u,stop,g,quit⟩ := refused_body_tail (w := x.w)
      (.seq terminalReport (Main.Image.whenLive (updateInvoke s))) off tag (by omega)
    have saved (i : ℕ) (hi : i < (wordsV b.val).length) :
        u (x.areas.incumbent+i) = im.2 (x.areas.incumbent+i) := by
      rw [vector_length] at hi
      exact (g _ (by simp [stopWrites,show ctl=256 by rfl]; omega)).trans
        (ret.saved _ (by change x.s ≤ x.areas.incumbent+i; omega)
          (by change x.areas.incumbent+i < x.c.ptr-1; omega)
          (by change x.areas.incumbent+i ≠ x.s+3; omega))
    have scope : stopWrites ⊆ footprint x.w :=
      (by decide : stopWrites ⊆ Finset.range 258).trans Finset.subset_union_left
    refine ⟨u,7,enlarge (by have := c.hiG; omega) c.wdG stop,le_rfl,le_rfl,h.inc,quit,
      ⟨(g 0 (by decide)).trans ret.parent,(g 1 (by decide)).trans ret.breakReg,
        (g 2 (by decide)).trans ret.top,(g 16 (by decide)).trans ret.incumbent,
        by rw [vector_length]; exact (g 18 (by decide)).trans ret.count,
        (g 25 (by decide)).trans tag,fun i hi => (saved i hi).trans (h.live.current fit i hi)⟩,
      own.step (g.mono scope)⟩
  have body : PSim (s.prices.window x.a) L (lowered (loopBody s)) (Head s x d F E b cash J)
      (fun _ => 27+guardCost+7) (fun _ => 0) (fun _ _ u => Stopped s x F b J u) := by
    rw [loopBody_lowered]
    refine PSim.assoc (PSim.seq q tail fun mode m t hm ht => ⟨(mode,m),⟨hm,ht⟩,by simp,fun u hu => hu⟩)
  refine PSim.whileMore (r := (4 : Fin 256)) (fun mode m h => by
      change 0 < m 4; rw [(entry mode m h).1]; decide) c.reg
    (fun mode m h => by change bits (m 4) ≤ _; rw [(entry mode m h).1]
                        exact Main.Impl.Merge.Rank.address_word _ c.one_le)
    body (stopped_done c F b J) ?_
  intro mode m u hm hu
  refine ⟨(),⟨hu.inc,by simp [Finsupp.update_apply,show ctl=256 by rfl,hu.off],
    end_back hu.out (by omega),hu.own.step ((SameOutside.refl _ _).update (ctl_owned _) 1)⟩,?_,?_⟩
  · have := cost mode m hm; simp; omega
  · rintro w ⟨ret,own⟩
    refine ⟨?_,?_⟩
    · rw [final]; exact ret
    · rw [journal]; exact own

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
