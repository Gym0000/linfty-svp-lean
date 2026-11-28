import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.PSim
import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Update

/-! # Call sites with the entry memory in the postcondition

`call_at`, `call_side` and `budget_call` of round 3 existentially forget the
entry memory, which loses the cursor facts of the caller. These versions are
indexed (`PSim`) and keep the entry memory. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination
open private Budget.stable_cell Budget.stage_subset from LinftySVP.Layered.Impl.Terminal.BudgetInvoke
open private gap_read from LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Call

/-- An abstract call, indexed, keeping the staged memory. -/
theorem call_atP {E w c : Window} {ps : List ℤ} {pg : ℕ} (g : Geometry w c ps pg) {site : Main.Site}
    {t : Text} {L : ℕ} {ys : List ℤ} {X : HProp} {model : Comp (List ℤ)} {dec : Memory → List ℤ}
    {kc : ℕ} {Y : List ℤ} (eqn : model = costed kc Y)
    (comp : Component t ⟨Unit,List ℤ,fun _ => staged w c (X ∗ Parked w c ps []),
        fun y => resumed site w c (packet c y ∗ Parked w c ps []),dec,fun _ => model⟩ E L)
    (child : ∀ h, packet c ys h → X h) (room : 1 ≤ pg) (nonempty : Y ≠ []) (F : HProp)
    {ι : Type} (Pre : ι → Memory → Prop) (pre : ∀ i m, Pre i m → Owns w F m ∧ Staged w c ps [] ys m) :
    PSim E L (lowered t) Pre (fun _ => kc) (fun _ => 0)
      (fun _ m u => Owns w F u ∧ Resumed w c site ps [] Y u ∧ ∀ j ∈ gapCells w c ps 0, u j = m j) := by
  refine PSim.ofCall comp () eqn fun i m hm => ⟨Gap w c ps 0 m ∗ F,?_,fun u hu => ?_⟩
  · have h := (pre i m hm).1.fill (staged_heap (saved := []) g room (pre i m hm).2 child)
    rwa [sep_assoc] at h
  · obtain ⟨own,res⟩ := resumed_raw (saved := []) g nonempty room hu
    exact ⟨⟨own,res,gap_read (holds_right hu)⟩,by simp⟩

/-- The same with a side heap consumed and produced by the child. -/
theorem call_sideP {E w c : Window} {ps : List ℤ} {pg : ℕ} (g : Geometry w c ps pg)
    {site : Main.Site} (untested : site.testsTag = false)
    {t : Text} {L : ℕ} {ys : List ℤ} {X J : HProp} {J' : List ℤ → HProp}
    {model : Comp (List ℤ)} {dec : Memory → List ℤ} {kc : ℕ} {Y : List ℤ} (eqn : model = costed kc Y)
    (comp : Component t ⟨Unit,List ℤ,fun _ => staged w c ((X ∗ J) ∗ Parked w c ps []),
        fun y => resumed site w c ((packet c y ∗ J' y) ∗ Parked w c ps []),dec,fun _ => model⟩ E L)
    (hJ : High J) (hJ' : ∀ y, High (J' y)) (hc : 258 < c.ptr)
    (child : ∀ h, packet c ys h → X h) (room : 1 ≤ pg) (nonempty : Y ≠ []) (F : HProp)
    {ι : Type} (Pre : ι → Memory → Prop) (pre : ∀ i m, Pre i m → Owns w (J ∗ F) m ∧ Staged w c ps [] ys m) :
    PSim E L (lowered t) Pre (fun _ => kc) (fun _ => 0)
      (fun _ m u => Owns w (J' Y ∗ F) u ∧ Resumed w c site ps [] Y u ∧
        ∀ j ∈ gapCells w c ps 0, u j = m j) := by
  have pk0 : ∀ r, Parked w c ps [] r → r 0 = none := fun r hr =>
    High.parked ps [] hc r hr 0 (by decide)
  refine PSim.ofCall comp () eqn fun i m hm => ⟨Gap w c ps 0 m ∗ F,?_,fun u hu => ?_⟩
  · have h := (pre i m hm).1.fill (staged_heap (saved := []) g room (pre i m hm).2 child)
    rw [sep_assoc] at h
    change holds (_ ∗ Gap w c ps 0 m ∗ J ∗ F) m at h
    rw [← sep_swap J (Gap w c ps 0 m) F, ← sep_assoc] at h
    exact holds_mono (sep_mono (fun _ hs => stage_side hJ hs pk0) (fun _ hf => hf)) h
  · have moved := holds_mono (sep_mono (fun _ hs => resume_side (hJ' Y) untested pk0 hs)
      (fun _ hf => hf)) hu
    rw [sep_assoc, sep_swap (J' Y) (Gap w c ps 0 m) F] at moved
    obtain ⟨own,res⟩ := resumed_raw (saved := []) g nonempty room moved
    exact ⟨⟨own,res,gap_read (holds_right moved)⟩,by simp⟩

theorem guardCost_eq : guardCost = (Main.Impl.Leaf.prepareCost+3) + (enterOps+24+leaveOps) +
    (Main.Impl.Leaf.receiveCost+20) := by
  unfold guardCost; omega

/-- The `.reportBudget` search site, indexed, with the entry memory kept. -/
theorem budget_callP (s : Image)
    (budget : s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver .reportBudget)
    {a : Input} {w : Window} {p : Main.Request a .terminal} {g z xs ys b}
    (hpq : p = Main.Request.terminal g z xs ys b)
    (hp : s.base.image.available s.base.image.reduction p w) (sz : sized w a p.levels p.payload)
    (hiG : w.hi ≤ (s.prices.window a).hi) (wdG : w.width ≤ (s.prices.window a).width)
    {L : ℕ} (hl : s.base.image.limit ≤ L) (R : HProp)
    (left fee dst len : ℕ) (lw : left ≤ Wcap a.n a.S) (fw : fee ≤ Wcap a.n a.S)
    (gap : Frame.spill p w+3 < (childWindow p w (Site.spill p)).ptr-1)
    (cap : (childWindow p w (Site.spill p)).ptr+4 ≤ w.hi) (dr : dst ≤ w.hi) (nr : len ≤ w.hi)
    {ι : Type} (Pre : ι → Memory → Prop)
    (hpre : ∀ i m, Pre i m → BudgetPre w R p dst len left fee m) :
    PSim (s.prices.window a) L (lowered (budgetSearch s)) Pre (fun _ => guardCost) (fun _ => 0)
      (fun _ m u => Owns w R u ∧
        Budget.ReturnState p w (childWindow p w (Site.spill p)) dst len left fee m u) := by
  have spill1 : Site.spill p = 1 := by subst hpq; rfl
  have spill1' : @Site.spill a Main.Site.reportBudget.parent p = 1 := by subst hpq; rfl
  set c := childWindow p w (Site.spill p) with hc
  let G := s.prices.window a
  have hi := w.above
  have top : c.hi = w.hi := by simp [c,childWindow,Window.atOffset]
  have cptr : c.ptr = w.ptr+p.payload.length+1+page a.n a.S := by
    simp [c,childWindow,Window.atOffset,spill1]
  have pagePos : 1 ≤ page a.n a.S := by
    have : 0 < page a.n a.S := by unfold page pageFactor; positivity
    omega
  have spEq : Frame.spill p w = w.ptr+p.payload.length+1 := rfl
  have cheap := (payload_fits_word a).trans
    (sz.2.trans (show w.width ≤ (w.env 0).width by simp [Window.env]; omega))
  have values := Main.Impl.Merge.work_width a lw fw
  have lword := (values (left : ℤ) (by simp [Request.payload])).trans cheap
  have fword := (values (fee : ℤ) (by simp [Request.payload])).trans cheap
  obtain ⟨fits,comps⟩ := budget a w p (.workCheck left fee) hp sz trivial trivial values
    (fun h => by cases h) [] (by rw [spill1', Nat.one_mul]; exact pagePos) L hl
  obtain ⟨comp⟩ := comps ()
  have compG : Component (s.base.image.call Main.Site.reportBudget
      (s.base.image.text Main.Site.reportBudget.child))
      ⟨Unit,List ℤ,fun _ => staged w c (localPre c a 1 [0,(left : ℤ),(fee : ℤ)] ∗ Parked w c p.payload []),
        fun y => resumed .reportBudget w c (packet c y ∗ Parked w c p.payload []),readPacket c,
        fun _ => guardModel a left fee⟩ G L := Image.liftWindow G comp hiG wdG
  have geo : Geometry w c p.payload (page a.n a.S) := ⟨cptr,top⟩
  -- 1. prepare
  have s1 : PSim G L (lowered prepareBudget) Pre (fun _ => Main.Impl.Leaf.prepareCost+3) (fun _ => 0)
      (fun _ m t => SameOutside (Budget.stageWrites c) m t ∧ Budget.Staged w c left fee t) := by
    refine PSim.ofPath (Main.Impl.Leaf.prepareCost+3) fun i m hm => ?_
    obtain ⟨own,wal,h7,h9,h10⟩ := hpre i m hm
    obtain ⟨u,path,f,st⟩ := Budget.prepare_path (w := w) (c := c) top (by omega) (by omega)
      (by omega) wal.base wal.breakReg wal.top h7 h9 h10 lword fword
    exact ⟨u,_,enlarge hiG wdG path,le_rfl,by simp,f,st⟩
  -- 2. the abstract call
  let Pre2 : ι × Memory → Memory → Prop := fun im t => Pre im.1 im.2 ∧
    SameOutside (Budget.stageWrites c) im.2 t ∧ Budget.Staged w c left fee t
  have s2 := call_atP (E := G) geo (guardModel_eq a left fee) compG (ys := [0,(left : ℤ),(fee : ℤ)])
    (fun h hp => ⟨fits,hp⟩) pagePos (guardReply_ne left fee) R Pre2 (by
      rintro ⟨i,m⟩ t ⟨hm,f,st⟩
      obtain ⟨own,wal,_⟩ := hpre i m hm
      refine ⟨own.step (f.mono (Budget.stage_subset (by omega) cap)),
        ⟨st.parent,st.child,st.zero,st.data,?_,fun i hi => absurd hi (by simp),st.link⟩⟩
      intro i hi
      have := Budget.stable_cell f (show w.ptr ≤ w.ptr+i by omega)
        (show w.ptr+i < c.ptr-1 by simp only [List.length_cons] at hi; omega)
      exact this.trans (wal.packet i hi))
  -- 3. receive
  let Pre3 : ι × Memory → Memory → Prop := fun im v => Pre im.1 im.2 ∧ ∃ t,
    (SameOutside (Budget.stageWrites c) im.2 t ∧ Budget.Staged w c left fee t) ∧ Owns w R v ∧
      Resumed w c .reportBudget p.payload [] (guardReply left fee) v ∧
      ∀ j ∈ gapCells w c p.payload 0, v j = t j
  have s3 : PSim G L (lowered receiveBudget) Pre3 (fun _ => Main.Impl.Leaf.receiveCost+20) (fun _ => 0)
      (fun im _ u => Owns w R u ∧ Budget.ReturnState p w c dst len left fee im.2 u) := by
    refine PSim.ofPath (Main.Impl.Leaf.receiveCost+20) fun im v hv => ?_
    obtain ⟨hm,t,⟨f,st⟩,ownV,res,gapEq⟩ := hv
    obtain ⟨own,wal,h7,h9,h10⟩ := hpre im.1 im.2 hm
    set m := im.2
    have stable (j : ℕ) (lo : Frame.spill p w ≤ j) (hj : j < c.ptr-1) : v j = m j :=
      (gapEq j (by unfold gapCells; exact Finset.mem_Ico.mpr ⟨by rw [spEq] at lo; omega, hj⟩)).trans
        (Budget.stable_cell (w := w) f (by rw [spEq] at lo; omega) hj)
    obtain ⟨w0,w1⟩ := guardReply_words left fee
    have word (i : ℕ) (hi : i < (guardReply left fee).length) :
        v (c.ptr+1+i) = (guardReply left fee)[i] := by
      have := res.packet.word i hi
      rw [Finsupp.update_apply, if_neg (by omega)] at this
      exact this
    have info : Budget.ReturnInput w c p.payload.length dst len left fee v := by
      refine ⟨res.base,?_,?_,?_,?_,?_,?_⟩
      · have := res.parent 0 (Nat.succ_pos _)
        rw [Nat.add_zero] at this; exact this
      · exact (stable _ le_rfl (by omega)).trans wal.child
      · exact (stable (Frame.spill p w+1) (by omega) (by omega)).trans wal.incumbent
      · exact (stable (Frame.spill p w+2) (by omega) (by omega)).trans wal.sizeReg
      · have hl0 : 0 < (guardReply left fee).length := List.length_pos_iff.mpr (guardReply_ne _ _)
        have := word 0 hl0
        rw [List.getElem?_eq_getElem hl0] at w0
        simpa [Option.some.injEq] using this.trans (Option.some.inj w0)
      · intro le
        have e1 := w1 le
        have hl1 : 1 < (guardReply left fee).length := by
          by_contra hn; rw [List.getElem?_eq_none (by omega)] at e1; cases e1
        rw [List.getElem?_eq_getElem hl1] at e1
        simpa using (word 1 hl1).trans (Option.some.inj e1)
    have nw : bits (len : ℤ) ≤ (w.env 0).width := Main.Impl.Merge.Rank.address_word w nr
    obtain ⟨u,k,path,kb,g,src,size,status,flag,rem⟩ := Budget.receive_path (w := w) (c := c)
      (len := p.payload.length) (src := dst) (size := len) (left := left) (fee := fee) info
      (by omega) (by omega) (Main.Impl.Merge.Rank.address_word w dr) nw lword
    change SameOutside (insert (Frame.spill p w+3) Budget.bankWrites) v u at g
    have keep (i : ℕ) (lo : w.ptr ≤ i) (ne : i ≠ Frame.spill p w+3) : u i = v i :=
      g i (by simp [Budget.bankWrites,show ctl=256 by rfl,ne]; omega)
    have retFrame : insert (Frame.spill p w+3) Budget.bankWrites ⊆ footprint w := by
      intro i h; simp [Budget.bankWrites,show ctl=256 by rfl] at h; simp [footprint]; omega
    have reg (i : ℕ) (hi : i < 3) : u i = v i :=
      g i (by simp [Budget.bankWrites,show ctl=256 by rfl]; omega)
    have v1 : v 1 = 257 := by
      have := res.packet.brkReg
      rw [Finsupp.update_apply, if_neg (by decide)] at this; exact this
    have v2 : v 2 = w.hi := by
      have := res.packet.top
      rw [Finsupp.update_apply, if_neg (by decide)] at this
      rw [this, top]
    refine ⟨u,k,enlarge hiG wdG path,kb,by simpa using kb,ownV.step (g.mono retFrame),
      ⟨?_,?_,rem,src,size,status,flag,(reg 0 (by decide)).trans res.base,
        (reg 1 (by decide)).trans v1,(reg 2 (by decide)).trans v2⟩⟩
    · intro i ix
      have lb : w.ptr+i < Frame.spill p w := by simp only [List.length_cons] at ix; omega
      exact (keep _ (by omega) (by omega)).trans (res.parent i ix)
    · intro i lo hj ne
      exact (keep i (by omega) ne).trans (stable i lo hj)
  -- compose
  have both := PSim.seq (K := fun _ => (enterOps+24+leaveOps)+(Main.Impl.Leaf.receiveCost+20))
    (post := fun im _ u => Owns w R u ∧ Budget.ReturnState p w c dst len left fee im.2 u) s2 s3
    (fun im t v ht hv => ⟨im,⟨ht.1,t,ht.2,hv⟩,by simp,fun u hu => hu⟩)
  refine PSim.seq s1 both (fun i m t hm ht => ⟨(i,m),⟨hm,ht⟩,?_,fun u hu => hu⟩)
  simp only [guardCost_eq]; omega

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
