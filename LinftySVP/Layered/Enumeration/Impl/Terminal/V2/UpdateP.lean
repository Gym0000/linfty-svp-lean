import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.BudgetP

/-! # The `.reportUpdate` invocation, indexed, keeping the entry memory -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination
open Main.Impl.Terminal.Packet (Stored)
open private Update.receive_outside Update.receive_subset from LinftySVP.Layered.Impl.Terminal.UpdateInvoke
open private Update.doneWrites from LinftySVP.Layered.Impl.Terminal.UpdateReturn

theorem update_callP (s : Image) (update : s.CallAt .reportUpdate)
    {a : Input} {w : Window} {p : Main.Request a .terminal} {g z xs ys b0}
    (hpq : p = Main.Request.terminal g z xs ys b0) (sz : sized w a 8 p.payload)
    (hiG : w.hi+6 ≤ (s.prices.window a).hi) (wdG : w.width ≤ (s.prices.window a).width)
    (rootHi : w.hi ≤ (rootWindow a).hi) (rootW : w.width ≤ (rootWindow a).width)
    {L : ℕ} (hl : s.limit ≤ L) (R : HProp)
    (j : Journal a.n) (space : j.rows.length < s.prices.slots a)
    (b : Candidate a.B) (inc : incumbent a b) (x : Vec a.n) (wb : WordBound a (wordsV x))
    (bounded : (Main.Request.update b x).widthOK) (temp dst left : ℕ)
    (low : Frame.spill p w+3 < dst) (gap : dst+2*a.n ≤ (childWindow p w (Site.spill p)).ptr-1)
    (parent : w.ptr < temp)
    (before : temp+(updatePacket b x).length ≤ (childWindow p w (Site.spill p)).ptr-1)
    {ι : Type} (Pre : ι → Memory → Prop)
    (hpre : ∀ i m, Pre i m → UpdatePre s.prices a w R p j b x temp dst left m) :
    PSim (s.prices.window a) L (lowered (updateInvoke s)) Pre
      (fun _ => updateFee a (s.prices.callback.atInput a)) (fun _ => 0)
      (fun _ m u => Owns w (journalRep s.prices a (j.push a.B x) ∗ (IsArray w.hi (s.prices.handle a) ∗ R)) u ∧
        Update.ReturnState p w (childWindow p w (Site.spill p)) dst (Model.update b x) m u) := by
  have spill1 : Site.spill p = 1 := by subst hpq; rfl
  set c := childWindow p w (Site.spill p) with hc
  let G := s.prices.window a
  set P := s.prices with hP
  let pkt := updatePacket b x
  have hi := w.above
  have hl6 : (P.handle a).length = 6 := rfl
  have top : c.hi = w.hi := by simp [c,childWindow,Window.atOffset]
  have cwidth : c.width = w.width := by simp only [c,childWindow,Window.atOffset]
  have cptr : c.ptr = w.ptr+p.payload.length+1+page a.n a.S := by
    simp [c,childWindow,Window.atOffset,spill1]
  have spEq : Frame.spill p w = w.ptr+p.payload.length+1 := rfl
  have pagePos : 1 ≤ page a.n a.S := by
    have : 0 < page a.n a.S := by unfold page pageFactor; positivity
    omega
  have hsz : w.ptr+p.payload.length+1+8*page a.n a.S ≤ w.hi := sz.1
  have plen : pkt.length = 2+2*a.n*a.n+4*a.n := update_payload_length a b x
  have fitsPage := (extra_handle_fits_pages P a b x).1
  have pktH : pkt ++ P.handle a = [1] ++ wordsB a.B ++ wordsV b.val ++ wordsV x ++ P.handle a := rfl
  rw [← pktH] at fitsPage
  simp only [List.length_append] at fitsPage
  have szc : sized c a 5 (pkt ++ P.handle a) := by
    refine ⟨?_,by rw [cwidth]; exact sz.2⟩
    have h1 := sz.1
    simp only [List.length_append] at h1 ⊢
    rw [cptr, top]
    have : 8*page a.n a.S = page a.n a.S + page a.n a.S + 5*page a.n a.S + page a.n a.S := by ring
    omega
  have cheap := (payload_fits_word a).trans
    (sz.2.trans (show w.width ≤ (w.env 0).width by simp [Window.env]; omega))
  have words : ∀ z ∈ pkt, bits z ≤ (w.env 0).width := fun z hz => (bounded z hz).trans cheap
  -- the frozen call contract
  obtain ⟨comp⟩ := update a w c (.update j b x) trivial
    ⟨top.trans_le rootHi,cwidth.trans_le rootW,space,inc,wb⟩ (by rw [top]; omega) top.le rootHi rootW
    p.payload [] (by simp; omega) L hl ()
  have geo : Geometry w c p.payload (page a.n a.S) := ⟨cptr,top⟩
  -- 1. prepare
  have s1 : PSim G L (lowered prepareUpdate) Pre (fun _ => 8*pkt.length+12+(15+(20+0))) (fun _ => 0)
      (fun _ m t => SameOutside (prepareFrame c pkt.length) m t ∧
        Update.Staged w c (pkt ++ P.handle a) t) := by
    refine PSim.ofPath (8*pkt.length+12+(15+(20+0))) fun i m hm => ?_
    obtain ⟨own,wal,h7,h16,h18,dat⟩ := hpre i m hm
    obtain ⟨u,path,f,st⟩ := prepare_update_path (P := P) (a := a) (w := w) (c := c) (src := temp)
      (xs := pkt) (by omega) wdG hiG wal.base wal.breakReg wal.top h7 h16 h18 parent before top
      (by rw [top, cptr]; omega) dat words (stored_of_array own)
    exact ⟨u,_,path,le_rfl,by simp,f,st⟩
  -- 2. the call
  have callModel_eq : ((costed enterOps ()).bind fun _ =>
      (costed (2*P.callback.atInput a) (wordsV (Model.update b x).val ++ P.handle a)).bind
        fun y => costed leaveOps y) =
      costed (enterOps+2*P.callback.atInput a+leaveOps) (wordsV (Model.update b x).val ++ P.handle a) := by
    simp [costed, Nat.add_assoc]
  let Pre2 : ι × Memory → Memory → Prop := fun im t => Pre im.1 im.2 ∧
    SameOutside (prepareFrame c pkt.length) im.2 t ∧ Update.Staged w c (pkt ++ P.handle a) t
  have s2 := call_sideP (E := G) geo (site := .round) rfl callModel_eq comp (High.journal P a j)
    (fun _ => High.journal P a (j.push a.B x)) (by rw [cptr]; omega) (ys := pkt ++ P.handle a)
    (fun h hp => ⟨szc,hp⟩) pagePos (by simp [Prices.handle]) (IsArray w.hi (P.handle a) ∗ R) Pre2 (by
      rintro ⟨i,m⟩ t ⟨hm,f,st⟩
      obtain ⟨own,wal,_⟩ := hpre i m hm
      refine ⟨own.step (f.mono (prepareFrame_sub (by omega) (by rw [cptr] at *; omega))),
        ⟨st.parent,st.child,st.zero,st.data,?_,fun i hi => absurd hi (by simp),st.link⟩⟩
      intro i hi
      have := f (w.ptr+i) (prepareFrame_out (c := c) (n := pkt.length) (w := w) (by omega)
        (by simp only [List.length_cons] at hi; rw [cptr]; omega))
      exact this.trans (wal.packet i hi))
  -- 3. receive
  let ws := wordsV (Model.update b x).val
  have wlen : ws.length = 2*a.n := vector_length _
  have fresh : ∀ z ∈ ws, bits z ≤ (w.env 0).width := by
    dsimp only [ws]; rw [Main.Impl.Candidate.update_words_if]; split
    · exact fun z hz => words z (List.mem_append_right _ hz)
    · exact fun z hz => words z (List.mem_append_left _ (List.mem_append_right _ hz))
  let Y := wordsV (Model.update b x).val ++ P.handle a
  let Pre3 : ι × Memory → Memory → Prop := fun im v => Pre im.1 im.2 ∧ ∃ t,
    (SameOutside (prepareFrame c pkt.length) im.2 t ∧ Update.Staged w c (pkt ++ P.handle a) t) ∧
      Owns w (journalRep P a (j.push a.B x) ∗ (IsArray w.hi (P.handle a) ∗ R)) v ∧
      Resumed w c .round p.payload [] Y v ∧ ∀ i ∈ gapCells w c p.payload 0, v i = t i
  have s3 : PSim G L (lowered receiveUpdate) Pre3 (fun _ => 8*(2*a.n)+23) (fun _ => 0)
      (fun im _ u => Owns w (journalRep P a (j.push a.B x) ∗ (IsArray w.hi (P.handle a) ∗ R)) u ∧
        Update.ReturnState p w c dst (Model.update b x) im.2 u) := by
    refine PSim.ofPath (8*(2*a.n)+23) fun im v hv => ?_
    obtain ⟨hm,t,⟨f,st⟩,ownV,res,gapEq⟩ := hv
    have pre := hpre im.1 im.2 hm
    set m := im.2
    have wal := pre.2.1
    have stable (k : ℕ) (lo : Frame.spill p w ≤ k) (hk : k < c.ptr-1) : v k = m k :=
      (gapEq k (by unfold gapCells; exact Finset.mem_Ico.mpr ⟨by rw [spEq] at lo; omega, hk⟩)).trans
        (f k (prepareFrame_out (w := w) (by rw [spEq] at lo; omega) hk))
    have upd (k : ℕ) (hk : k ≠ 0) : (v.update 0 c.ptr) k = v k := by
      rw [Finsupp.update_apply, if_neg hk]
    have v1 : v 1 = 257 := (upd 1 (by decide)).symm.trans res.packet.brkReg
    have dat : Stored v (c.ptr+1) ws := by
      intro i hi
      have := res.packet.word i (by rw [List.length_append]; exact Nat.lt_add_right _ hi)
      rw [upd _ (by omega), List.getElem_append_left hi] at this
      exact this
    obtain ⟨u,path,f3,inc',src,cnt,succ,flag,brk⟩ := Update.receive_path (w := w) (c := c)
      (len := p.payload.length) (dst := dst) (xs := ws) res.base v1
      (by have := res.parent 0 (Nat.succ_pos _); rw [Nat.add_zero] at this; exact this)
      ((stable _ le_rfl (by omega)).trans wal.child)
      ((stable (Frame.spill p w+1) (by omega) (by omega)).trans wal.incumbent)
      (by rw [wlen]; exact (stable (Frame.spill p w+2) (by omega) (by omega)).trans wal.sizeReg)
      (by omega) (by rw [wlen]; omega) (by rw [wlen, cptr]; omega) dat fresh
    have lowReg (k : ℕ) (hk : k < 3) : k ∉ Update.receiveWrites dst ws.length := by
      simp [Update.receiveWrites,Update.reloadWrites,Main.Impl.Leaf.Copy.writes,
        Main.Impl.Leaf.Copy.bankWrites,Update.doneWrites,Finset.mem_Ico]
      omega
    have keep (k : ℕ) (lo : w.ptr ≤ k) (out : k < dst ∨ dst+ws.length ≤ k) : u k = v k :=
      f3 k (Update.receive_outside lo out)
    refine ⟨u,_,enlarge (by omega) wdG path,(by rw [wlen]),(by rw [wlen]),
      ownV.step (f3.mono (Update.receive_subset (by omega) (by rw [wlen]; omega))),
      ⟨?_,?_,inc',src,cnt,succ,flag,?_,?_,?_,brk⟩⟩
    · intro i hi
      have lb : w.ptr+i < Frame.spill p w := by simp only [List.length_cons] at hi; omega
      exact (keep _ (by omega) (by omega)).trans (res.parent i hi)
    · intro k lo hk out
      exact (keep k (by omega) out).trans (stable k lo hk)
    · exact (f3 0 (lowReg 0 (by decide))).trans res.base
    · exact (f3 1 (lowReg 1 (by decide))).trans v1
    · exact (f3 2 (lowReg 2 (by decide))).trans (by rw [← upd 2 (by decide), res.packet.top, top])
  have both := PSim.seq (K := fun _ => (enterOps+2*P.callback.atInput a+leaveOps)+(8*(2*a.n)+23))
    (post := fun im _ u => Owns w (journalRep P a (j.push a.B x) ∗ (IsArray w.hi (P.handle a) ∗ R)) u ∧
      Update.ReturnState p w c dst (Model.update b x) im.2 u) s2 s3
    (fun im t v ht hv => ⟨im,⟨ht.1,t,ht.2,hv⟩,by simp,fun u hu => hu⟩)
  refine PSim.seq s1 both (fun i m t hm ht => ⟨(i,m),⟨hm,ht⟩,?_,fun u hu => hu⟩)
  simp only [updateFee, plen]; omega

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
