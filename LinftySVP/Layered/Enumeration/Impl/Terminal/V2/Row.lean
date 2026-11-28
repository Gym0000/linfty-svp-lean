import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.StartEnd
import LinftySVP.Layered.Enumeration.Impl.Terminal.Trace

/-! Match the ID-ordered report trace and close the installed terminal row. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Compose Main.Impl.Terminal Main.Impl.Terminal.Termination Main.Impl.Terminal.Execution
open Directory.ModelGroups

private theorem fold_agrees (x : ScanPacket) (cb : ℕ) (ev : List (ScanEvent x.a.n))
    (b : Candidate x.a.B) (J : Journal x.a.n) (pre : List (ReportOccurrence x.a.n)) (cash clock : ℕ) :
    let t := (ev.foldl (advance x.fee) (⟨pre,none,clock⟩,cash)).1
    let charged := ev.map ScanEvent.forget
    runBest x charged cash (shadowBest b pre) = ⟨shadowBest b t.processed,t.stop⟩ ∧
      runJournal x charged cash (pre.foldl (fun j o => j.push x.a.B o.diff) J) =
        t.processed.foldl (fun j o => j.push x.a.B o.diff) J ∧
      clock+runCost x cb charged cash+pre.length*(3*cb) = t.ops+t.processed.length*(3*cb) := by
  induction ev generalizing pre cash clock with
  | nil => simp [runBest,runJournal,runCost]
  | cons e es ih =>
    cases e with
    | setup k =>
      by_cases paid : k ≤ cash
      · simp only [List.map_cons,List.foldl_cons,ScanEvent.forget,runBest,runJournal,runCost,advance,
          Option.isSome_none,Bool.false_eq_true,ite_false,ite_eq_left paid]
        obtain ⟨best,log,cost⟩ := ih pre (cash-k) (clock+k)
        exact ⟨best,log,by omega⟩
      · simp only [List.map_cons,List.foldl_cons,ScanEvent.forget,runBest,runJournal,runCost,advance,
          Option.isSome_none,Bool.false_eq_true,ite_false,ite_eq_right paid]
        rw [stopped_fold (stop := rfl)]
        exact ⟨rfl,rfl,rfl⟩
    | close =>
      simp only [List.map_cons,List.foldl_cons,ScanEvent.forget,runBest,runJournal,runCost,advance,
        Option.isSome_none,Bool.false_eq_true,ite_false]
      obtain ⟨best,log,cost⟩ := ih pre cash (clock+3)
      exact ⟨best,log,by omega⟩
    | report o =>
      by_cases paid : x.fee ≤ cash
      · simp only [List.map_cons,List.foldl_cons,ScanEvent.forget,runBest,runJournal,runCost,advance,
          Option.isSome_none,Bool.false_eq_true,ite_false,ite_eq_left paid]
        obtain ⟨best,log,cost⟩ := ih (pre++[o]) (cash-x.fee) (clock+2*x.fee)
        have step : shadowBest b (pre++[o]) = applyPair (shadowBest b pre) (o.left,o.right) := by
          simp [shadowBest,applyPair,ReportOccurrence.diff,List.foldl_append]
        rw [step] at best
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ReportOccurrence.diff] at log
        simp only [List.length_append,List.length_singleton,Nat.add_mul,one_mul] at cost
        exact ⟨best,log,by omega⟩
      · simp only [List.map_cons,List.foldl_cons,ScanEvent.forget,runBest,runJournal,runCost,advance,
          Option.isSome_none,Bool.false_eq_true,ite_false,ite_eq_right paid]
        rw [stopped_fold (stop := rfl)]
        exact ⟨rfl,rfl,rfl⟩

def traceOf (x : ScanPacket) : TerminalTrace x.a.n :=
  terminalTrace x.a.B x.fee (Wcap x.a.n x.a.S) x.grid x.center x.left x.right

def traceResult (x : ScanPacket) : SearchResult x.a.B :=
  ⟨shadowBest x.original (traceOf x).processed,(traceOf x).stop⟩

def traceJournal (x : ScanPacket) (j : Journal x.a.n) : Journal x.a.n :=
  (traceOf x).processed.foldl (fun acc o => acc.push x.a.B o.diff) j

def traceCost (p : Prices) (x : ScanPacket) : ℕ :=
  (traceOf x).ops+(1+(traceOf x).processed.length)*(3*p.callback.atInput x.a)+packetGlue x.a.n x.a.S

theorem trace_agrees (x : ScanPacket) (cb : ℕ) (j : Journal x.a.n)
    (paid : initialFee x ≤ Wcap x.a.n x.a.S) :
    runBest x (initialEvents x) (reserved x.a x.total) x.original = traceResult x ∧
    runJournal x (initialEvents x) (reserved x.a x.total) j = traceJournal x j ∧
    initialFee x+runCost x cb (initialEvents x) (reserved x.a x.total) =
      (groupedRun x.fee (Wcap x.a.n x.a.S) x.grid x.center x.left x.right x.original).2+
        (traceOf x).processed.length*(3*cb) := by
  let es := eventsFor x.a.B x.grid x.center x.left x.right x.fee
  have projection : es.map ScanEvent.forget = initialEvents x := by
    change ((groupsOf x).flatMap (groupEvents (L x) (R x) x.grid.ell x.fee)).map ScanEvent.forget =
      (groupsOf x).flatMap (Events.forGroup x)
    cases groupsOf x with
    | nil => rfl
    | cons g gs => exact cursor_forget (Execution.State.setup 0 g gs)
  have cash : Wcap x.a.n x.a.S-initialFee x = reserved x.a x.total := by
    rw [initialFee_total]
    rfl
  have trace : (es.foldl (advance x.fee) (⟨[],none,initialFee x⟩,reserved x.a x.total)).1 = traceOf x := by
    unfold traceOf
    rw [trace_eq_events]
    change _ = (if initialFee x ≤ Wcap x.a.n x.a.S then
      ((es.foldl (advance x.fee) (⟨[],none,initialFee x⟩,Wcap x.a.n x.a.S-initialFee x)).1)
      else ⟨[],some .work,3⟩)
    rw [ite_eq_left paid,cash]
  have align := fold_agrees x cb es x.original j [] (reserved x.a x.total) (initialFee x)
  dsimp only at align
  rw [projection,trace] at align
  have feeMatch : (traceOf x).ops =
      (groupedRun x.fee (Wcap x.a.n x.a.S) x.grid x.center x.left x.right x.original).2 :=
    terminalTrace_charge x.a.B x.fee (Wcap x.a.n x.a.S) x.grid x.center x.left x.right x.original
  rw [feeMatch] at align
  simpa only [shadowBest,List.foldl_nil,List.length_nil,zero_mul,Nat.add_zero,
    traceResult,traceJournal] using align

private theorem boundary_budget {s : Image} (pay : Covers s.prices need) (a : Input) :
    56+finishCost a ≤ s.prices.callback.atInput a := by
  have nx : a.n ≤ a.X := by unfold Input.X; omega
  have power : a.n ≤ a.X ^ 128 := nx.trans (Nat.le_self_pow (by decide) _)
  have one : 1 ≤ a.X ^ 128 := Nat.one_le_pow _ _ a.positive
  have cost : 56+finishCost a ≤ 121*a.X ^ 128 := by unfold finishCost; omega
  have h := pay a
  change (10^61+1)*a.X^128 ≤ s.prices.callback.atInput a at h
  exact cost.trans ((Nat.mul_le_mul_right _ (by decide)).trans h)

private theorem report_width (s : Image) : ReportWordsBound s.base.image.reduction := by
  let b := s.base
  have red := b.reducedWordsBound b.gammaWordsBound _ b.reductionGeometry
  have node := b.nodeWordsBound _ b.reductionGeometry b.gammaSpan red
  exact b.reportWordsBound _ b.reductionGeometry (b.listWordsBound _ b.reductionGeometry node)

private theorem context_at {s : Image} {L : ℕ} {x : ScanPacket} {w : Window}
    (hb : s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver .reportBudget)
    (hu : s.CallAt .reportUpdate) (hl : s.limit ≤ L)
    (virtual : x.w = virtualWindow w)
    (ht : TerminalAt s.base.image.reduction x.a x.grid x.center x.left x.right)
    (inc : incumbent x.a x.original) (high : w.hi ≤ (rootWindow x.a).hi)
    (wide : w.width ≤ (rootWindow x.a).width)
    (size : sized w x.a 10 (x.req.payload ++ s.prices.handle x.a)) : Ctx s L x := by
  have sz := virtual_sized size
  rw [← virtual] at sz
  have dom : x.req.domain s.base.image.reduction := ⟨ht,inc⟩
  have wd : x.req.widthOK := terminal_payload_widthOK s.base x.a _ _ _ _ _ ht inc
  have main := Image.windowBounds s.prices x.a
  have top : x.w.hi+6 ≤ w.hi := by
    rw [virtual]
    change w.hi-6+6 ≤ w.hi
    have above := w.above
    have room := size.1
    change w.ptr+(x.req.payload++s.prices.handle x.a).length+1+10*page x.a.n x.a.S ≤ w.hi at room
    omega
  have width : x.w.width ≤ (rootWindow x.a).width := by rw [virtual]; exact wide
  exact ⟨hb,hu,hl,s.base.reductionGeometry,report_width s,
    ⟨⟨trivial,dom,wd⟩,fun impossible => by cases impossible⟩,sz,x.fits dom sz,
    top.trans (high.trans main.1),width.trans main.2,by omega,width⟩

private def traceReply (p : Prices) (x : ScanPacket) : List ℤ :=
  answerWords (fun _ : Unit => []) (match (traceOf x).stop with | none => .ok () | some e => .error e) ++
    wordsV (traceResult x).best.val ++ p.handle x.a

private theorem reply_eq (p : Prices) (x : ScanPacket) :
    traceReply p x = encoding (traceResult x) ++ p.handle x.a := by
  exact congrArg (fun ws => ws ++ p.handle x.a) (result_encoding (traceResult x))

private theorem run_terminal {s : Image} {L : ℕ}
    (pay : Covers s.prices need)
    (hb : s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver .reportBudget)
    (hu : s.CallAt .reportUpdate) (hl : s.limit ≤ L)
    (x : ScanPacket) (w : Window) (virtual : x.w = virtualWindow w)
    (J : Journal x.a.n) (F : HProp)
    (ok : available s.prices s.base.image.reduction x.a w (.terminal x.grid x.center x.left x.right x.original J)) :
    PSim (s.prices.window x.a) L (lowered (installedText s))
      (fun (_ : Unit) m => holds ((localPre w x.a 10 (x.req.payload ++ s.prices.handle x.a) ∗
        journalRep s.prices x.a J) ∗ F) m)
      (fun _ => traceCost s.prices x) (fun _ => 0)
      (fun _ _ u => holds ((packet w (traceReply s.prices x) ∗ journalRep s.prices x.a (traceJournal x J)) ∗ F) u) := by
  by_cases size : sized w x.a 10 (x.req.payload ++ s.prices.handle x.a)
  swap
  · refine PSim.of_false fun _ m h => size ?_
    obtain ⟨_,part⟩ := holds_left (holds_left h)
    exact part.1
  obtain ⟨hi,width,geom,inc,rows⟩ := ok
  have c := context_at hb hu hl virtual geom inc hi width size
  have top := hi.trans (Image.windowBounds s.prices x.a).1
  have lists := x.req.listsFit_of_domain s.base.image.reduction c.available.1.2.1
  have paid : initialFee x ≤ Wcap x.a.n x.a.S :=
    Bootstrap.first_reservation x.a.n x.a.S x.left.length x.right.length lists.1 lists.2
  obtain ⟨best,log,charge⟩ := trace_agrees x (s.prices.callback.atInput x.a) J paid
  let loopCost := initialFee x+runCost x (s.prices.callback.atInput x.a)
    (initialEvents x) (reserved x.a x.total)
  have begin_ := start_run (L := L) virtual top c.wdG F J
  have finish := finish_run (L := L) virtual top c.wdG c.sized.2 F (traceJournal x J) (traceResult x)
  have tail := PSim.seq (K := fun (_ : Unit) => loopCost+finishCost x.a)
    (post := fun _ _ u => holds ((packet w (traceReply s.prices x) ∗ journalRep s.prices x.a (traceJournal x J)) ∗ F) u)
    (first_loop c pay F J rows) finish (fun _ _ _ _ h => by
      rw [best,log] at h
      exact ⟨(),h,by rw [Nat.add_zero],fun _ h => by simpa only [reply_eq] using h⟩)
  refine PSim.seq begin_ tail fun _ _ _ _ h => ⟨(),h,?_,fun _ hu => hu⟩
  dsimp only [loopCost]
  have feeMatch : (traceOf x).ops =
      (groupedRun x.fee (Wcap x.a.n x.a.S) x.grid x.center x.left x.right x.original).2 :=
    terminalTrace_charge x.a.B x.fee (Wcap x.a.n x.a.S) x.grid x.center x.left x.right x.original
  rw [charge,← feeMatch,traceCost,Nat.add_mul,one_mul]
  have extras := boundary_budget pay x.a
  omega

private def terminalPort (s : Image) (x : ScanPacket) (w : Window)
    (J : Journal x.a.n) : Protocol :=
  port s.prices s.base.image.reduction x.a w (.terminal x.grid x.center x.left x.right x.original J)

private theorem terminal_halts {s : Image} (pay : Covers s.prices need)
    (hb : s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver .reportBudget)
    (hu : s.CallAt .reportUpdate) (x : ScanPacket) (w : Window)
    (virtual : x.w = virtualWindow w) (J : Journal x.a.n)
    (ok : available s.prices s.base.image.reduction x.a w (.terminal x.grid x.center x.left x.right x.original J)) :
    ∃ B, Halts Main.ctl (lowered (installedText s)) (terminalPort s x w J).entry B := by
  obtain ⟨B,run⟩ := run_terminal pay hb hu (L := s.limit) le_rfl x w virtual J emp ok
  refine ⟨B,fun st ⟨input,h⟩ live => ?_⟩
  cases input
  change holds (localPre w x.a 10 (x.req.payload ++ s.prices.handle x.a) ∗ journalRep s.prices x.a J) st.mem at h
  exact (run () st (by simpa only [sep_emp] using h) live).2

private def terminal_certificate {s : Image} (pay : Covers s.prices need)
    (hb : s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver .reportBudget)
    (hu : s.CallAt .reportUpdate) (x : ScanPacket) (w : Window)
    (virtual : x.w = virtualWindow w) (J : Journal x.a.n)
    (ok : available s.prices s.base.image.reduction x.a w (.terminal x.grid x.center x.left x.right x.original J)) :
    Certificate (installedText s) (terminalPort s x w J) :=
  let h := terminal_halts pay hb hu x w virtual J ok
  ⟨canon h.choose_spec,h.choose,fun st _ => (canon_bound _ st).le⟩

private theorem terminal_refines {s : Image} (pay : Covers s.prices need)
    (hb : s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver .reportBudget)
    (hu : s.CallAt .reportUpdate) (x : ScanPacket) (w : Window)
    (virtual : x.w = virtualWindow w) (J : Journal x.a.n)
    (ok : available s.prices s.base.image.reduction x.a w (.terminal x.grid x.center x.left x.right x.original J))
    (L : ℕ) (hl : s.limit ≤ L) :
    Contract (terminal_certificate pay hb hu x w virtual J ok) (s.prices.window x.a) L := by
  change Refines (canon (terminal_halts pay hb hu x w virtual J ok).choose_spec)
    (terminalPort s x w J).pre (terminalPort s x w J).post
    (terminalPort s x w J).decode (terminalPort s x w J).model
    ((s.prices.window x.a).unit L) L ((s.prices.window x.a).env L)
  apply Sim.toRefines
  · intro input mem holdsPre
    exact ⟨input,holdsPre⟩
  · intro out mem holdsPost
    exact packet_unique w out mem (holds_left holdsPost)
  · intro input st F holdsPre live
    cases input
    obtain ⟨_,run⟩ := run_terminal pay hb hu hl x w virtual J F ok
    have h := (run () st holdsPre live).1
    have sim := h.toSim le_rfl (traceReply s.prices x)
    exact sim.weaken rfl (fun _ k hk => ⟨k,hk,le_rfl⟩) (fun _ _ _ ⟨rfl,good⟩ => good)

def terminalRow (s : Image) (pay : Covers s.prices need)
    (hb : s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver .reportBudget)
    (hu : s.CallAt .reportUpdate) :
    s.LocalRow .terminalCollect (installedText s) where
  certificate a w q ok := by
    cases q with
    | terminal g z xs ys b j =>
      exact terminal_certificate pay hb hu ⟨a,virtualWindow w,g,z,xs,ys,b⟩ w rfl j ok
  refines a w q ok L hl := by
    cases q with
    | terminal g z xs ys b j =>
      exact terminal_refines pay hb hu ⟨a,virtualWindow w,g,z,xs,ys,b⟩ w rfl j ok L hl

def remaining : Remaining where
  row s _ paid _ budget update := terminalRow s paid budget update

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2

namespace LinftySVP.Layered.Enumeration.Impl.Terminal

def terminalExport : TerminalExport := V2.remaining.export

end LinftySVP.Layered.Enumeration.Impl.Terminal
