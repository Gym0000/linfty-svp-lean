import LinftySVP.Layered.Impl.Dispatch.Prepare
import LinftySVP.Layered.Impl.Dispatch.Receive
import LinftySVP.Layered.Impl.Amplify.Loop

/-! Invoke either solver with an empty spill and an exact gap frame. The
receive reads the same return that the child call's certificate describes. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Dispatch
open Algorithm Structured Model Kit Calls Compose
open Amplify (Frame gap child child_hi)

abbrev gapFrame (a : Input) (w : Window) (m : Memory) (F : HProp) : HProp :=
  exactCells (gapCells (request a) w (child a w)) m ∗ F

def callLaw {β : Type} (law : Comp β) : Comp β :=
  (costed enterOps ()).bind fun _ => law.bind fun v => costed leaveOps v

abbrev callPort (site : Site) {a : Input} {i : Id} (q : Request a i) (w : Window)
    (law : Comp (Candidate a.B)) : Protocol :=
  let c := child a w
  ⟨Unit,Candidate a.B,fun _ => staged w c (q.input c ∗ parked (request a) w c []),
    fun v => resumed site w c (candidateRep c a v ∗ parked (request a) w c []),
    readCandidate c a,fun _ => callLaw law⟩

theorem small_comp (s : Image) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    (h : s.CallAt r sm .smallSolver) {a : Input} {w : Window} (hp : s.available r (request a) w)
    (fit : sized w a (treeDepth a.n+30) (seeded a)) (hn : a.n < s.cutoff.value)
    {L : ℕ} (hL : s.limit ≤ L) :
    Nonempty (Component (s.call .smallSolver (s.part .exactSmall))
      (callPort .smallSolver (Request.exactSmall : Request a .exactSmall) w (small sm a.B a.valid hn)) w L) := by
  have width : (Request.exactSmall : Request a .exactSmall).widthOK := by
    intro z hz
    apply seeded_bits a
    rw [Amplify.len_split]
    exact List.mem_append_left _ hz
  obtain ⟨_, comp⟩ := h a w (request a) .exactSmall hp fit trivial trivial width (fun _ => hn)
    [] (by simpa only [List.length_nil, Site.spill, Nat.zero_add, Nat.one_mul] using Nat.succ_le_of_lt (Amplify.page_pos a)) L hL
  have sub := comp ()
  simp only [protocol,resultPort,dite_eq_left hn] at sub
  exact sub

theorem large_comp (s : Image) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    (h : s.CallAt r sm .largeSolver) {a : Input} {w : Window} (hp : s.available r (request a) w)
    (fit : sized w a (treeDepth a.n+30) (seeded a)) {L : ℕ} (hL : s.limit ≤ L) :
    Nonempty (Component (s.call .largeSolver s.amplifiedText)
      (callPort .largeSolver (Request.amplify : Request a .amplify) w (amplified r a.B a.valid)) w L) := by
  obtain ⟨_, comp⟩ := h a w (request a) .amplify hp fit trivial trivial
    (fun _ hz => seeded_bits a hz) (by intro e; cases e)
    [] (by simpa only [List.length_nil, Site.spill, Nat.zero_add, Nat.one_mul] using Nat.succ_le_of_lt (Amplify.page_pos a)) L hL
  exact comp ()

theorem callLaw_eq {β : Type} (law : Comp β) : callLaw law = Comp.pay (enterOps+leaveOps) law := by
  simp only [callLaw, costed, Amplify.pay_bind, Comp.pure_bind, Amplify.bind_pay, Comp.bind_pure, Comp.pay_pay, Nat.add_comm]

def invoke (s : Image) (site : Site) (callee : Text) (small : Bool) : Text :=
  .seq (prepareWith (lengthOp small)) (.seq (s.call site callee) receiveSmallSolver)

theorem invoke_small (s : Image) (own : Installed s) :
    s.invoke .smallSolver (s.part .exactSmall) = invoke s .smallSolver (s.part .exactSmall) true := by
  unfold Image.invoke
  rw [own.prepareSmall, own.receiveSmall]
  rfl

theorem invoke_large (s : Image) (own : Installed s) :
    s.invoke .largeSolver s.amplifiedText = invoke s .largeSolver s.amplifiedText false := by
  unfold Image.invoke
  rw [own.prepareLarge, own.receiveLarge]
  rfl

private theorem prepare_run {a : Input} {w : Window} (fr : Frame a w) {i : Id}
    (q : Request a i) (fits : sized (child a w) a q.levels q.payload)
    {small : Bool} (pay : q.payload = payload a small) (rank : small = true → a.n = 1)
    {L : ℕ} {F : HProp} (t : State) (hs : holds (ready a w ∗ F) t.mem) (live : t.halted = false) :
    Run w L (lowered (prepareWith (lengthOp small))) t (costed (prepareCost a) ())
      (fun _ u => u (gap a w) = (child a w).ptr ∧
        holds (staged w (child a w) (q.input (child a w) ∗ parked (request a) w (child a w) []) ∗
          gapFrame a w u F) u) (prepareCost a) := by
  obtain ⟨cells, _, inPacket⟩ := holds_left hs
  obtain ⟨u,k,path,kb,frame,h⟩ := prepare_path fr (packetData ⟨cells,inPacket⟩) small rank
  have own : holds (Owned w ∗ F) u :=
    replaceSlice hs (fun _ h => packet_domain h.2) frame ⟨u,rfl⟩
  have stagedHere := stage (request a) q w (child a w) u own (Frame.gap_lt (a := a) (w := w))
    (child_hi a w) fits h.staged.base h.staged.cptr h.staged.zero h.staged.link h.staged.input
    (pay.symm ▸ h.staged.packet)
  exact ((Run.path path t rfl live kb () ⟨h.savedChild,stagedHere⟩).mono kb).weaken rfl
    (fun _ j hj => ⟨j,hj,le_rfl⟩) (fun _ _ _ h => h.2)

private theorem solver_run {a : Input} {w : Window} (fr : Frame a w) {i : Id}
    {q : Request a i} {L : ℕ} {site : Site} {code : Text} {law : Comp (Candidate a.B)}
    (comp : Component code (callPort site q w law) w L) {F : HProp} (t : State)
    (hs : holds ((callPort site q w law).pre () ∗ gapFrame a w t.mem F) t.mem) (live : t.halted = false) :
    Run w L (lowered code) t (Comp.pay (enterOps+leaveOps) law)
      (fun v u => Returned (request a) w (child a w) (wordsV v.val) t.mem u ∧ holds (Owned w ∗ F) u)
      comp.certificate.ceiling := by
  refine (Run.ofComponent comp () t _ hs live).congr (callLaw_eq law) ?_
  intro v u _ hu
  exact unstage (request a) w (child a w) (Frame.gap_lt (a := a) (w := w)) (child_hi a w) fr.child_le hu

/-- Stop the second fragment from each actual supported return of the first. -/
theorem seq_stops {w : Window} {L A B : ℕ} {α : Type} {m : Comp α} {post : α → Memory → Prop}
    {a b : Stmt} {s : State} (first : Run w L a s m post A)
    (second : ∀ v t, v ∈ m.value.support → t.halted = false → post v t.mem →
      ∃ law, StopsWithin Main.ctl b t law B) :
    ∃ law, StopsWithin Main.ctl (.seq a b) s law (A+B) := by
  classical
  obtain ⟨law₁, stop₁⟩ := first.2
  obtain ⟨joint, stop, value, rep, _⟩ := first.1
  have each : ∀ z ∈ law₁.support, ∃ law, StopsWithin Main.ctl b z.2 law B := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((StopsAt.unique ⟨A,stop₁⟩ stop) ▸ hz)
    apply second p.2 p.1.2 _ (stop₁.running p.1 hz) (rep p hp)
    rw [← value]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨p,hp,rfl⟩
  let next : ℕ × State → PMF (ℕ × State) := fun z =>
    if hz : z ∈ law₁.support then (each z hz).choose else PMF.pure z
  refine ⟨_,Calls.StopsWithin.seqTight stop₁ next (fun z hz => ?_)⟩
  simpa only [next,dite_eq_left hz] using (each z hz).choose_spec

/-- The two invocations have the same glue budget. Child instructions retain
their own model charge. -/
def invokeCost (a : Input) : ℕ := prepareCost a + ((enterOps+leaveOps) + receiveCost a)

private theorem invoke_law {a : Input} (law : Comp (Candidate a.B)) :
    ((costed (prepareCost a) ()).bind fun _ =>
      (Comp.pay (enterOps+leaveOps) law).bind fun v => costed (receiveCost a) v) =
    Comp.pay (invokeCost a) law := by
  simp only [invokeCost,costed,Amplify.pay_bind,Comp.pure_bind,Amplify.bind_pay,Comp.bind_pure,Comp.pay_pay,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem invoke_run (s : Image) {site : Site} {callee : Text} {a : Input} {w : Window}
    (fr : Frame a w) {i : Id} (q : Request a i) (fits : sized (child a w) a q.levels q.payload)
    {small : Bool} (pay : q.payload = payload a small) (rank : small = true → a.n = 1)
    {L : ℕ} {law : Comp (Candidate a.B)}
    (comp : Component (s.call site callee) (callPort site q w law) w L)
    (inc : ∀ v ∈ law.value.support, incumbent a v)
    {F : HProp} (t : State) (hs : holds (ready a w ∗ F) t.mem) (live : t.halted = false) :
    Run w L (lowered (invoke s site callee small)) t (Comp.pay (invokeCost a) law)
      (fun v u => holds (candidateRep w a v ∗ F) u) (prepareCost a+(comp.certificate.ceiling+receiveCost a)) := by
  have first := prepare_run fr q fits pay rank (L := L) t hs live
  refine (Run.bind first (fun _ t₁ _ live₁ _ hp => ?_)).congr (invoke_law law) (fun _ _ _ h => h)
  refine Run.bind (solver_run fr comp t₁ hp.2 live₁) (fun v t₂ hv live₂ _ ret => ?_)
  have width : ∀ z ∈ wordsV v.val, bits z ≤ (w.env 0).width := by
    rw [Comp.value_pay] at hv
    exact fun z hz => Amplify.payload_word fr.fit (incumbent_bits a v (inc v hv) z hz)
  obtain ⟨_,path,frame,packet⟩ := receive_path fr rfl hp.1 ret.1 width
  have out := replaceSlice ret.2 (fun _ h => owned_domain h) frame packet.packet
  exact (Run.path path t₂ rfl live₂ le_rfl v out).weaken rfl
    (fun _ k hk => ⟨k,hk,le_rfl⟩) (fun y u _ ⟨eq,h⟩ => eq.symm ▸ h)

theorem invoke_stops (s : Image) {site : Site} {callee : Text} {a : Input} {w : Window}
    (fr : Frame a w) {i : Id} (q : Request a i) (fits : sized (child a w) a q.levels q.payload)
    {small : Bool} (pay : q.payload = payload a small) (rank : small = true → a.n = 1)
    {L : ℕ} {law : Comp (Candidate a.B)}
    (comp : Component (s.call site callee) (callPort site q w law) w L)
    {F : HProp} (t : State) (hs : holds (ready a w ∗ F) t.mem) (live : t.halted = false) :
    ∃ d, StopsWithin Main.ctl (lowered (invoke s site callee small)) t d
      (prepareCost a+(comp.certificate.ceiling+receiveCost a)) :=
  seq_stops (prepare_run fr q fits pay rank (L := L) t hs live) fun _ t₁ _ live₁ hp =>
    seq_stops (solver_run fr comp t₁ hp.2 live₁) fun _ t₂ _ live₂ ret =>
      receive_stops fr hp.1 t₂ ret.1 live₂

end LinftySVP.Layered.Main.Impl.Dispatch
