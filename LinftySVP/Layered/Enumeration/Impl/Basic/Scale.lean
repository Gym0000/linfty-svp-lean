import LinftySVP.Layered.Enumeration.Impl.Basic.Model
import LinftySVP.Layered.Impl.Basic.Scale

/-! `USim` on `s.prices.window a` for one scale trial (`s.scaleText`), chaining
the six guarded legacy search sites and the enumeration `.terminal` site while
threading both the strict incumbent `bj.1` and the persistent journal `bj.2`. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Basic

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model
open Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical

set_option linter.unusedSectionVars false

private theorem atOffset_width (w : Window) (len spill stride : ℕ) :
    (w.atOffset len spill stride).width = w.width := rfl

private theorem kid_width (a : Input) (w : Window) : (kid a w).width = w.width :=
  atOffset_width w _ _ _

structure ECtx (s : Image) (a : Input) (w : Window) (upper L : ℕ) : Prop where
  inst : basicCode.Installed s
  cov : Covers s.prices basicNeed
  res : ResourceBounds s.prices s.base
  hi : w.hi ≤ (rootWindow a).hi
  wd : w.width ≤ (rootWindow a).width
  capOk : upper + basicCredit a ≤ s.prices.slots a
  fit : sized w a (treeDepth a.n + 20) (seeded a ++ s.prices.handle a)
  limit : s.limit ≤ L
  searchCall : ∀ k : SearchSite, k ≠ .reportBudget →
    s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver k.original
  termCall : s.CallAt .terminal

namespace ECtx
variable {s : Image} {a : Input} {w : Window} {upper L : ℕ}
  (x : ECtx s a w upper L)
include x

theorem fitOld : sized w a (treeDepth a.n + 20) (seeded a) :=
  sized_seeded_of_handle x.fit

theorem reg : Main.ctl < (s.prices.window a).hi := by
  change 256 < _
  unfold Prices.window Prices.vectors Prices.indexB Prices.indexA Prices.logBase cap
  dsimp only
  omega

theorem baseLimit : s.base.image.limit ≤ L :=
  (Nat.le_max_right ..).trans x.limit

theorem availOld :
    s.base.image.available s.base.image.reduction (.basic : Main.Request a .basic) w :=
  ⟨⟨trivial, trivial, fun _ hz => seeded_bits a hz⟩, fun e => nomatch e⟩

theorem gammaWords : GammaWordsBound := s.base.gammaWordsBound

theorem reducedWords : ReducedWordsBound s.base.image.reduction :=
  s.base.reducedWordsBound s.base.gammaWordsBound _ s.base.reductionGeometry

theorem nodeWords : NodeWordsBound s.base.image.reduction :=
  s.base.nodeWordsBound _ s.base.reductionGeometry s.base.gammaSpan x.reducedWords

theorem listWords : ListWordsBound s.base.image.reduction :=
  s.base.listWordsBound _ s.base.reductionGeometry x.nodeWords

end ECtx

/-! ## Trial postcondition and uniqueness -/

def EDone (p : Prices) (a : Input) (w : Window) (F : HProp)
    (upper nextDone rem : ℕ) (bj : BJ a) (u : Memory) : Prop :=
  incumbent a bj.1 ∧
  bj.2.rows.length ≤ upper + nextDone * Wcap a.n a.S ∧
  Owns w (journalRep p a bj.2 ∗ F) u ∧
  ∃ log, log.length ≤ logCap a ∧ EHome p a w (kid a w) rem (wordsV bj.1.val) log u

theorem EDone.ctl {p : Prices} {a : Input} {w : Window} {F : HProp}
    {upper nextDone rem : ℕ} {bj : BJ a} {v : Memory}
    (h : EDone p a w F upper nextDone rem bj v) :
    EDone p a w F upper nextDone rem bj (v.update Main.ctl 1) := by
  obtain ⟨inc, rlen, own, log, cap, home⟩ := h
  exact ⟨inc, rlen, own.ctl, log, cap, home.ctl⟩

theorem EDone.unique {p : Prices} {a : Input} {w : Window} {F : HProp}
    {upper nextDone rem : ℕ} {bj₁ bj₂ : BJ a} {u : Memory}
    (h₁ : EDone p a w F upper nextDone rem bj₁ u)
    (h₂ : EDone p a w F upper nextDone rem bj₂ u) : bj₁ = bj₂ := by
  obtain ⟨_, _, own₁, log₁, _, home₁⟩ := h₁
  obtain ⟨_, _, own₂, log₂, _, home₂⟩ := h₂
  have hb : bj₁.1 = bj₂.1 := Subtype.ext (wordsV_injective
    (home₁.best_unique home₂ ((wordsV_length _).trans (wordsV_length _).symm)))
  have hj : bj₁.2 = bj₂.2 := journalRep_unique
    (holds_left (holds_right own₁)) (holds_left (holds_right own₂))
  exact Prod.ext hb hj

/-! ## Generic guarded legacy search stage -/

section Stages
variable {s : Image} {a : Input} {w : Window} {upper L : ℕ}
  (x : ECtx s a w upper L) (F : HProp) {rem : ℕ}
  (pos : 0 < rem) (le : rem ≤ (grid a).length)
  {bj : BJ a} (inc : incumbent a bj.1)
  (jBound : bj.2.rows.length ≤ upper + ((grid a).length - rem) * Wcap a.n a.S)
include x pos le inc jBound

theorem esearch_stage {α : Type} {k : SearchSite} (hk : k ≠ .reportBudget)
    (keep : ∀ bw y, siteBest k.original bw y = bw)
    {next : Text} {lv : ℕ} {log ys : List ℤ}
    {M : Comp (Answer α)} {enc : α → List ℤ} {dec : Memory → List ℤ}
    (hys : sitePayload a k.original (wordsQ (scaleOf a rem)) log (wordsV bj.1.val) = ys)
    (compW : Component (s.base.image.call k.original (s.base.image.text k.original.child))
      ⟨Unit, List ℤ,
        fun _ => staged w (kid a w) (localPre (kid a w) a lv ys ∗
          Parked w (kid a w) (seeded a) (enumSaved s.prices a w (kid a w) rem (wordsV bj.1.val) log)),
        fun y => resumed k.original w (kid a w) (packet (kid a w) y ∗
          Parked w (kid a w) (seeded a) (enumSaved s.prices a w (kid a w) rem (wordsV bj.1.val) log)),
        dec,
        fun _ => (costed enterOps ()).bind fun _ =>
          (mapC (answerWords enc) M).bind fun y => costed leaveOps y⟩ w L)
    (sz : sized (kid a w) a lv ys)
    (shape : LogShape a k.original log)
    (words : ∀ z ∈ ys, bits z ≤ payloadBits a)
    (cap : log.length ≤ logCap a)
    (failCap : ∀ t : ℤ, (siteLog k.original log [t]).length ≤ logCap a)
    (okFacts : ∀ val, Except.ok val ∈ M.value.support →
      (∀ z ∈ enc val, bits z ≤ payloadBits a) ∧
      (siteLog k.original log (0 :: enc val)).length ≤ logCap a)
    {ok : α → Comp (BJ a)}
    (onOk : ∀ val, Except.ok val ∈ M.value.support →
      USim (s.prices.window a) L (lowered next)
        (fun u => Owns w (journalRep s.prices a bj.2 ∗ F) u ∧
          EHome s.prices a w (kid a w) rem (wordsV bj.1.val) (siteLog k.original log (0 :: enc val)) u)
        (ok val)
        (EDone s.prices a w F upper ((grid a).length - rem + 1) rem)) :
    USim (s.prices.window a) L (lowered (.seq (s.search k) (Main.Image.whenLive next)))
      (fun m => Owns w (journalRep s.prices a bj.2 ∗ F) m ∧
        EHome s.prices a w (kid a w) rem (wordsV bj.1.val) log m)
      (opStage (eprepCost a + erecvCost a + 13) M enc (Comp.pay 0 (Comp.pure bj)) ok)
      (EDone s.prices a w F upper ((grid a).length - rem + 1) rem) := by
  let p := s.prices
  let W := p.window a
  have bnds := Image.windowBounds p a
  let comp := Image.liftWindow W compW (x.hi.trans bnds.1) (x.wd.trans bnds.2)
  have bwLen := wordsV_length bj.1.val
  have fits := enumFits_of_cap p w (kid a w) rem bwLen cap
  have geo := kid_geometry a w
  have room : (kid a w).ptr + ys.length + 1 ≤ w.hi := by
    have h := sz.1; rw [geo.top] at h; omega
  have hsp : s.search k =
      .seq (searchPrepare k)
        (.seq (s.base.image.call k.original (s.base.image.text k.original.child)) (searchReceive k)) := by
    unfold Image.search
    rw [(x.inst.2.2.2.2.2 k hk).1, (x.inst.2.2.2.2.2 k hk).2]
    rfl
  have ret : ∀ y ∈ (mapC (answerWords enc) M).value.support,
      y ≠ [] ∧ (∀ z ∈ y, bits z ≤ payloadBits a) ∧
      (enumSaved p a w (kid a w) rem (wordsV bj.1.val) (siteLog k.original log y)).length + 1 ≤
        page a.n a.S ∧
      (siteLog k.original log y).length ≤ logCap a := by
    intro y hy
    rw [value_mapC] at hy
    obtain ⟨val, hval, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have facts := answer_ret a (enc := enc) val (fun v' e z hz => (okFacts v' (e ▸ hval)).1 z hz)
    have postCap : (siteLog k.original log (answerWords enc val)).length ≤ logCap a := by
      cases val with
      | ok val => exact (okFacts val hval).2
      | error _ => exact failCap _
    exact ⟨facts.1, facts.2, enumFits_of_cap p w (kid a w) rem bwLen postCap, postCap⟩
  have hinv := invoke_global_usim (W := W) geo comp (fun h hp => ⟨sz, hp⟩) fits
    (fun y hy => (ret y hy).1)
    (Entry := EHome p a w (kid a w) rem (wordsV bj.1.val) log)
    (Post := ELanded p a w (kid a w) k.original rem (wordsV bj.1.val) log)
    (fun mem hm => by
      subst hys
      exact searchPrepare_path (p := p) (a := a) (w := w) x.hi x.fitOld hk pos le bwLen shape cap words room hm)
    (fun y hy u hu => by
      obtain ⟨ne, yw, fits', cap'⟩ := ret y hy
      exact searchReceive_path (p := p) (a := a) (w := w) x.hi x.fitOld hk bwLen ne yw cap cap' fits' hu)
    (journalRep p a bj.2 ∗ F)
  rw [hsp]
  refine stage_usim x.reg hinv (fun y y' u h h' => h.2.unique h'.2)
    (fun y u h => h.2.flag) (fun _ _ h => h.ctl) ?_ ?_
  · intro e _ u hl
    have home := hl.2.home
    rw [keep] at home
    have jBound' : bj.2.rows.length ≤ upper + ((grid a).length - rem + 1) * Wcap a.n a.S := by
      rw [Nat.succ_mul]; omega
    exact ⟨inc, jBound', hl.1, siteLog k.original log (answerWords enc (.error e)), failCap _, home⟩
  · intro val hval
    refine (onOk val hval).imp ?_ (fun _ _ _ h => h)
    intro u hl
    have home := hl.2.home
    rw [keep] at home
    exact ⟨hl.1, home⟩

/-! ## Root and tree word-width helpers -/

private theorem eroot_words {ell : ℚ} (he : ell ∈ grid a) {d : GridData a.n}
    {z : Enumeration.Vec a.n} (hroot : RootAt s.base.image.reduction a ell d z) :
    ∀ w' ∈ gridWords d ++ wordsV z, bits w' ≤ payloadBits a := by
  obtain ⟨g, hr, hz⟩ := hroot
  have eqd := (root_return hz).1
  intro w' hw
  rcases List.mem_append.mp hw with hg | hz'
  · simp only [gridWords, List.mem_append] at hg
    rcases hg with (hgam | hell) | hdel
    · rw [eqd] at hgam
      exact x.reducedWords a ell he g hr w' hgam
    · rw [eqd] at hell
      exact seeded_bits a (mem_seeded_scale he hell)
    · exact root_mesh_bits s.base.image.reduction a he ⟨g, hr, hz⟩ w' hdel
  · exact x.nodeWords a d (treeDepth a.n) z (NodeAt.root he ⟨g, hr, hz⟩) w' hz'

private theorem etree_width {ell : ℚ} (he : ell ∈ grid a) {d : GridData a.n}
    {z : Enumeration.Vec a.n} (hroot : RootAt s.base.image.reduction a ell d z) :
    ∀ w' ∈ wordsB a.B ++ gridWords d ++ [(treeDepth a.n : ℤ)] ++ wordsV z,
      bits w' ≤ payloadBits a := by
  have rootW := eroot_words x pos le inc jBound he hroot
  intro w' hw
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with ((hB | hg) | hd) | hz
  · exact seeded_bits a (mem_seeded_basis hB)
  · exact rootW w' (List.mem_append_left _ hg)
  · rw [hd]; exact seeded_bits a mem_seeded_depth
  · exact rootW w' (List.mem_append_right _ hz)

/-! ## The seven stages of `s.scaleText` -/

theorem eterm_usim {d : GridData a.n} {z : Enumeration.Vec a.n}
    {xs ys : List (Enumeration.Vec a.n)}
    (hroot : RootAt s.base.image.reduction a (scaleOf a rem) d z)
    (hxs : Except.ok xs ∈ (build a.S d (treeDepth a.n) z).value.support)
    (hys : Except.ok ys ∈ (build a.S d (treeDepth a.n) z).value.support) :
    let t := terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) d z xs ys
    USim (s.prices.window a) L (lowered (s.invoke .terminal (by decide) s.terminalText))
      (fun m => Owns w (journalRep s.prices a bj.2 ∗ F) m ∧
        EHome s.prices a w (kid a w) rem (wordsV bj.1.val)
          (gridWords d ++ wordsV z ++ listWords xs ++ listWords ys) m)
      (Comp.pay (termTotalCost s.prices a (ecosts a).term t)
        (Comp.pure (shadowBest bj.1 t.processed,
          t.processed.foldl (fun acc o => acc.push a.B o.diff) bj.2)))
      (EDone s.prices a w F upper ((grid a).length - rem + 1) rem) := by
  intro t
  let p := s.prices
  let r := s.base.image.reduction
  let c := kid a w
  let log := gridWords d ++ wordsV z ++ listWords xs ++ listWords ys
  let old : Main.Request a .terminal := .terminal d z xs ys bj.1
  let req : Request a .terminalCollect := .terminal d z xs ys bj.1 bj.2
  let final := t.processed.foldl (fun acc o => acc.push a.B o.diff) bj.2
  let b' := shadowBest bj.1 t.processed
  let reply := answerWords (fun _ : Unit => []) (match t.stop with | none => .ok () | some e => .error e)
  let yExp := reply ++ wordsV b'.val ++ p.handle a
  have he := scaleOf_mem pos le
  have node : NodeAt r a d (treeDepth a.n) z := NodeAt.root he hroot
  have bwLen := wordsV_length bj.1.val
  have bwLen' := wordsV_length b'.val
  have inc' : incumbent a b' := shadowBest_incumbent inc t.processed
  have rootW := eroot_words x pos le inc jBound he hroot
  have bestW' := incumbent_bits a b' inc'
  have cap : log.length ≤ logCap a := by
    have lx := listWords_cap (build_length _ _ _ _ _ hxs)
    have ly := listWords_cap (build_length _ _ _ _ _ hys)
    dsimp [log]
    rw [List.length_append, List.length_append, rootWords_length]
    unfold logCap gridLen
    rw [Nat.mul_assoc]
    omega
  have fits := enumFits_of_cap p w c rem bwLen cap
  have geo := kid_geometry a w
  have termFitPage := (six_word_handle_fits_pages p a d z xs ys bj.1
    (build_length _ _ _ _ _ hxs) (build_length _ _ _ _ _ hys)).2.2
  have pagePos : 1 ≤ page a.n a.S := by omega
  have szTerm : sized c a 10 (old.payload ++ p.handle a) := by
    refine ⟨?_, ?_⟩
    · have hbig : w.ptr + (seeded a).length + 1 + (treeDepth a.n + 20) * page a.n a.S ≤ w.hi := x.fitOld.1
      have h12 : 12 * page a.n a.S ≤ (treeDepth a.n + 20) * page a.n a.S :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [sized, Window.fits, c, old]
      rw [geo.ptr, geo.top]
      omega
    · dsimp only [c]
      rw [kid_width]
      exact x.fitOld.2
  have jCap : bj.2.rows.length + Wcap a.n a.S ≤ p.slots a := by
    have hglen : (grid a).length ≤ scaleCountBound a.n a.S := scales_length a
    have hmul : ((grid a).length - rem + 1) * Wcap a.n a.S ≤ basicCredit a :=
      Nat.mul_le_mul_right _ (by omega)
    have hcap : upper + basicCredit a ≤ p.slots a := x.capOk
    rw [Nat.succ_mul] at hmul
    omega
  have cWd : c.width ≤ (rootWindow a).width := by dsimp only [c]; rw [kid_width]; exact x.wd
  have cAvail : available p r a c req :=
    ⟨(by (rw [geo.top]; exact x.hi)), cWd, ⟨⟨_, he, hroot⟩, hxs, hys⟩, inc, jCap⟩
  have cLt : c.ptr < c.hi := by
    have h := szTerm.1
    omega
  have savedRoom : w.ptr + (seeded a).length + 1 +
      (enumSaved p a w c rem (wordsV bj.1.val) log).length + 1 ≤ c.ptr := by
    rw [geo.ptr]; omega
  obtain ⟨compTerm⟩ := x.termCall a w c req trivial cAvail cLt (geo.top.le) x.hi x.wd
    (seeded a) (enumSaved p a w c rem (wordsV bj.1.val) log) savedRoom L x.limit ()
  have hpay_eq : wordsB a.B ++ log ++ wordsV bj.1.val ++ p.handle a = old.payload ++ p.handle a := by
    dsimp [old, Main.Request.payload, log]
    simp only [List.append_assoc]
  have widthPre : ∀ z' ∈ wordsB a.B ++ log ++ wordsV bj.1.val, bits z' ≤ payloadBits a := by
    intro z' hz
    dsimp only [log] at hz
    simp only [List.mem_append] at hz
    rcases hz with (hB | (((hg | hz0) | hx) | hy)) | hb
    · exact seeded_bits a (mem_seeded_basis hB)
    · exact rootW z' (List.mem_append_left _ hg)
    · exact rootW z' (List.mem_append_right _ hz0)
    · exact (x.listWords a d _ z node xs hxs) z' hx
    · exact (x.listWords a d _ z node ys hys) z' hy
    · exact (incumbent_bits a bj.1 inc) z' hb
  have roomTerm : c.ptr + (old.payload ++ p.handle a).length + 1 ≤ w.hi := by
    have h := szTerm.1; rw [geo.top] at h; omega
  have repLen : reply.length = 1 := termTag_length _
  have repWords : ∀ z' ∈ reply, bits z' ≤ payloadBits a :=
    (answer_ret a (enc := fun _ : Unit => []) _ (fun _ _ _ hz => nomatch hz)).2
  let childOps := t.ops + (1 + t.processed.length) * (3 * p.callback.atInput a) + packetGlue a.n a.S
  have hinvText : s.invoke .terminal (by decide) s.terminalText =
      .seq prepareTerminal (.seq (Image.call .terminal s.terminalText) receiveTerminal) := by
    unfold Image.invoke
    rw [x.inst.2.2.2.1, x.inst.2.2.2.2.1]
    rfl
  rw [hinvText]
  have hraw := invoke_term_usim (p := p) (a := a) (W := p.window a) geo (j := bj.2) (j' := final)
    (cP := eprepCost a) (cR := erecvCost a) (L := L)
    (ys := old.payload ++ p.handle a)
    (saved := enumSaved p a w c rem (wordsV bj.1.val) log)
    (X := localPre c a 10 (old.payload ++ p.handle a))
    (N := costed childOps yExp)
    compTerm (fun _ hp => ⟨szTerm, hp⟩) fits
    (fun y hy => by
      rw [costed_value, PMF.mem_support_pure_iff] at hy
      subst hy
      intro e
      have : yExp.length = 0 := by simp [e]
      dsimp [yExp] at this
      rw [List.length_append, List.length_append, repLen] at this
      omega)
    (Entry := EHome p a w c rem (wordsV bj.1.val) log)
    (Post := fun y u => EHome p a w c rem (wordsV b'.val) log u ∧ PacketData c y (u.update 0 c.ptr))
    (fun mem hm => by
      rw [← hpay_eq] at roomTerm ⊢
      exact prepareTerminal_path (p := p) (a := a) (w := w) x.hi x.fitOld pos le bwLen cap widthPre roomTerm hm)
    (fun y hy u hu => by
      rw [costed_value, PMF.mem_support_pure_iff] at hy
      exact receiveTerminal_path (p := p) (a := a) (w := w) x.hi x.fitOld hy repLen bwLen bwLen' repWords bestW' cap hu)
    F
  have mapped := USim.map (fun _ : List ℤ => (b', final)) hraw
    (post₂ := EDone p a w F upper ((grid a).length - rem + 1) rem) (by
      intro y u _ ⟨own, home, _⟩
      have hfinal_len : final.rows.length ≤ upper + ((grid a).length - rem + 1) * Wcap a.n a.S := by
        have hf1 := fold_push_rows_length a.B t.processed bj.2
        have hf2 := terminalReportCount a d z xs ys
        dsimp [final, t] at hf1 hf2 ⊢
        rw [Nat.succ_mul]
        omega
      exact ⟨inc', hfinal_len, own, log, cap, home⟩)
  have heq_model : ((Comp.pay (eprepCost a + erecvCost a + 13) (costed childOps yExp)).bind
      fun _ => Comp.pure (b', final)) =
      Comp.pay (termTotalCost p a (ecosts a).term t) (Comp.pure (b', final)) := by
    unfold costed
    rw [Comp.pay_pay, pay_bind, Comp.pure_bind]
    rfl
  rwa [heq_model] at mapped

theorem esecond_usim {d : GridData a.n} {z : Enumeration.Vec a.n}
    {xs : List (Enumeration.Vec a.n)}
    (hroot : RootAt s.base.image.reduction a (scaleOf a rem) d z)
    (hxs : Except.ok xs ∈ (build a.S d (treeDepth a.n) z).value.support) :
    USim (s.prices.window a) L
      (lowered (.seq (s.search .secondTree)
        (Main.Image.whenLive (s.invoke .terminal (by decide) s.terminalText))))
      (fun m => Owns w (journalRep s.prices a bj.2 ∗ F) m ∧
        EHome s.prices a w (kid a w) rem (wordsV bj.1.val)
          (gridWords d ++ wordsV z ++ listWords xs) m)
      (opStage (ecosts a).second (build a.S d (treeDepth a.n) z) listWords
        (Comp.pay 0 (Comp.pure bj)) fun ys =>
          let t := terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) d z xs ys
          Comp.pay (termTotalCost s.prices a (ecosts a).term t)
            (Comp.pure (shadowBest bj.1 t.processed,
              t.processed.foldl (fun acc o => acc.push a.B o.diff) bj.2)))
      (EDone s.prices a w F upper ((grid a).length - rem + 1) rem) := by
  have he := scaleOf_mem pos le
  have node : NodeAt s.base.image.reduction a d (treeDepth a.n) z := NodeAt.root he hroot
  have bwLen := wordsV_length bj.1.val
  have lx := listWords_cap (build_length _ _ _ _ _ hxs)
  have cap : (gridWords d ++ wordsV z ++ listWords xs).length ≤ logCap a := by
    rw [List.length_append, rootWords_length]
    unfold logCap gridLen; rw [Nat.mul_assoc]; omega
  have width := etree_width x pos le inc jBound he hroot
  have h := x.searchCall .secondTree (by decide) a w .basic
    (.build d ⟨treeDepth a.n, Nat.lt_succ_self _⟩ z) x.availOld x.fitOld trivial node width
    (fun e => nomatch e)
    (enumSaved s.prices a w (kid a w) rem (wordsV bj.1.val) (gridWords d ++ wordsV z ++ listWords xs))
    (by show _ ≤ 1 * page a.n a.S; rw [Nat.one_mul]; exact enumFits_of_cap s.prices w (kid a w) rem bwLen cap)
    L x.baseLimit
  have take := tree_take d z (listWords xs)
  refine esearch_stage x F pos le inc jBound (k := .secondTree) (by decide) (fun _ _ => rfl)
    (by show wordsB a.B ++ List.take _ _ ++ [_] ++ List.take _ (List.drop _ _) = _
        rw [take.1, take.2]; rfl)
    (Classical.choice (h.2 ())) h.1
    (by show gridLen a.n + 2 * a.n ≤ _; rw [List.length_append, rootWords_length]; omega)
    width cap (fun _ => by change (_ ++ ([] : List ℤ)).length ≤ _; rw [List.append_nil]; exact cap)
    ?_ ?_
  · intro ys hys
    refine ⟨x.listWords a d _ z node ys hys, ?_⟩
    have ly := listWords_cap (build_length _ _ _ _ _ hys)
    change (gridWords d ++ wordsV z ++ listWords xs ++ listWords ys).length ≤ _
    rw [List.length_append, List.length_append, rootWords_length]
    unfold logCap gridLen; rw [Nat.mul_assoc]; omega
  · intro ys hys
    exact eterm_usim x F pos le inc jBound hroot hxs hys

theorem efirst_usim {d : GridData a.n} {z : Enumeration.Vec a.n}
    (hroot : RootAt s.base.image.reduction a (scaleOf a rem) d z) :
    USim (s.prices.window a) L
      (lowered (.seq (s.search .firstTree)
        (Main.Image.whenLive (.seq (s.search .secondTree)
          (Main.Image.whenLive (s.invoke .terminal (by decide) s.terminalText))))))
      (fun m => Owns w (journalRep s.prices a bj.2 ∗ F) m ∧
        EHome s.prices a w (kid a w) rem (wordsV bj.1.val) (gridWords d ++ wordsV z) m)
      (opStage (ecosts a).first (build a.S d (treeDepth a.n) z) listWords
        (Comp.pay 0 (Comp.pure bj)) fun xs =>
        opStage (ecosts a).second (build a.S d (treeDepth a.n) z) listWords
          (Comp.pay 0 (Comp.pure bj)) fun ys =>
            let t := terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) d z xs ys
            Comp.pay (termTotalCost s.prices a (ecosts a).term t)
              (Comp.pure (shadowBest bj.1 t.processed,
                t.processed.foldl (fun acc o => acc.push a.B o.diff) bj.2)))
      (EDone s.prices a w F upper ((grid a).length - rem + 1) rem) := by
  have he := scaleOf_mem pos le
  have node : NodeAt s.base.image.reduction a d (treeDepth a.n) z := NodeAt.root he hroot
  have bwLen := wordsV_length bj.1.val
  have cap : (gridWords d ++ wordsV z).length ≤ logCap a := by
    rw [rootWords_length]; unfold logCap gridLen; rw [Nat.mul_assoc]; omega
  have width := etree_width x pos le inc jBound he hroot
  have h := x.searchCall .firstTree (by decide) a w .basic
    (.build d ⟨treeDepth a.n, Nat.lt_succ_self _⟩ z) x.availOld x.fitOld trivial node width
    (fun e => nomatch e)
    (enumSaved s.prices a w (kid a w) rem (wordsV bj.1.val) (gridWords d ++ wordsV z))
    (by show _ ≤ 1 * page a.n a.S; rw [Nat.one_mul]; exact enumFits_of_cap s.prices w (kid a w) rem bwLen cap)
    L x.baseLimit
  have take := tree_take d z []
  rw [List.append_nil] at take
  refine esearch_stage x F pos le inc jBound (k := .firstTree) (by decide) (fun _ _ => rfl)
    (by show wordsB a.B ++ List.take _ _ ++ [_] ++ List.take _ (List.drop _ _) = _
        rw [take.1, take.2]; rfl)
    (Classical.choice (h.2 ())) h.1
    (by show gridLen a.n + 2 * a.n ≤ _; rw [rootWords_length])
    width cap (fun _ => by change (_ ++ ([] : List ℤ)).length ≤ _; rw [List.append_nil]; exact cap)
    ?_ ?_
  · intro xs hxs
    refine ⟨x.listWords a d _ z node xs hxs, ?_⟩
    have lx := listWords_cap (build_length _ _ _ _ _ hxs)
    change (gridWords d ++ wordsV z ++ listWords xs).length ≤ _
    rw [List.length_append, rootWords_length]
    unfold logCap gridLen; rw [Nat.mul_assoc]; omega
  · intro xs hxs
    exact esecond_usim x F pos le inc jBound hroot hxs

theorem eroot_usim {g' : Gamma a.n} (hr : ReducedAt s.base.image.reduction a (scaleOf a rem) g') :
    USim (s.prices.window a) L
      (lowered (.seq (s.search .root)
        (Main.Image.whenLive (.seq (s.search .firstTree)
          (Main.Image.whenLive (.seq (s.search .secondTree)
            (Main.Image.whenLive (s.invoke .terminal (by decide) s.terminalText))))))))
      (fun m => Owns w (journalRep s.prices a bj.2 ∗ F) m ∧
        EHome s.prices a w (kid a w) rem (wordsV bj.1.val) (gammaWords g') m)
      (opStage (ecosts a).root (root a.B g' (scaleOf a rem))
        (fun dz : GridData a.n × Enumeration.Vec a.n => gridWords dz.1 ++ wordsV dz.2)
        (Comp.pay 0 (Comp.pure bj)) fun dz =>
        opStage (ecosts a).first (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure bj)) fun xs =>
        opStage (ecosts a).second (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure bj)) fun ys =>
            let t := terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) dz.1 dz.2 xs ys
            Comp.pay (termTotalCost s.prices a (ecosts a).term t)
              (Comp.pure (shadowBest bj.1 t.processed,
                t.processed.foldl (fun acc o => acc.push a.B o.diff) bj.2)))
      (EDone s.prices a w F upper ((grid a).length - rem + 1) rem) := by
  have he := scaleOf_mem pos le
  have bwLen := wordsV_length bj.1.val
  have cap := gammaWords_cap g'
  have width : ∀ w' ∈ [0] ++ wordsB a.B ++ gammaWords g' ++ wordsQ (scaleOf a rem),
      bits w' ≤ payloadBits a := by
    intro w' hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with ((hz | hB) | hg) | hell
    · rw [hz]; exact zero_bits a
    · exact seeded_bits a (mem_seeded_basis hB)
    · exact x.reducedWords a _ he g' hr w' hg
    · exact seeded_bits a (mem_seeded_scale he hell)
  have h := x.searchCall .root (by decide) a w .basic (.root g' (scaleOf a rem))
    x.availOld x.fitOld trivial ⟨he, hr⟩ width (fun e => nomatch e)
    (enumSaved s.prices a w (kid a w) rem (wordsV bj.1.val) (gammaWords g'))
    (by show _ ≤ 1 * page a.n a.S; rw [Nat.one_mul]; exact enumFits_of_cap s.prices w (kid a w) rem bwLen cap)
    L x.baseLimit
  refine esearch_stage x F pos le inc jBound (k := .root) (by decide) (fun _ _ => rfl) rfl
    (Classical.choice (h.2 ())) h.1 trivial width cap (fun _ => Nat.zero_le _) ?_ ?_
  · intro dz hz
    refine ⟨eroot_words x pos le inc jBound he ⟨g', hr, hz⟩, ?_⟩
    change (gridWords dz.1 ++ wordsV dz.2).length ≤ _
    rw [rootWords_length]; unfold logCap gridLen; rw [Nat.mul_assoc]; omega
  · intro dz hz
    exact efirst_usim x F pos le inc jBound ⟨g', hr, hz⟩

theorem eprep_usim {g : Gamma a.n} (hg : GammaAt a (scaleOf a rem) g) :
    USim (s.prices.window a) L
      (lowered (.seq (s.search .preprocess)
        (Main.Image.whenLive (.seq (s.search .root)
          (Main.Image.whenLive (.seq (s.search .firstTree)
            (Main.Image.whenLive (.seq (s.search .secondTree)
              (Main.Image.whenLive (s.invoke .terminal (by decide) s.terminalText))))))))))
      (fun m => Owns w (journalRep s.prices a bj.2 ∗ F) m ∧
        EHome s.prices a w (kid a w) rem (wordsV bj.1.val) (gammaWords g) m)
      (opStage (ecosts a).prep (preprocess s.base.image.reduction a.S (scaleOf a rem) g)
        gammaWords (Comp.pay 0 (Comp.pure bj)) fun g' =>
        opStage (ecosts a).root (root a.B g' (scaleOf a rem))
          (fun dz : GridData a.n × Enumeration.Vec a.n => gridWords dz.1 ++ wordsV dz.2)
          (Comp.pay 0 (Comp.pure bj)) fun dz =>
        opStage (ecosts a).first (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure bj)) fun xs =>
        opStage (ecosts a).second (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure bj)) fun ys =>
            let t := terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) dz.1 dz.2 xs ys
            Comp.pay (termTotalCost s.prices a (ecosts a).term t)
              (Comp.pure (shadowBest bj.1 t.processed,
                t.processed.foldl (fun acc o => acc.push a.B o.diff) bj.2)))
      (EDone s.prices a w F upper ((grid a).length - rem + 1) rem) := by
  have he := scaleOf_mem pos le
  have bwLen := wordsV_length bj.1.val
  have cap := gammaWords_cap g
  have width : ∀ w' ∈ wordsB a.B ++ wordsQ (scaleOf a rem) ++ gammaWords g,
      bits w' ≤ payloadBits a := by
    intro w' hw
    simp only [List.mem_append] at hw
    rcases hw with (hB | hell) | hgw
    · exact seeded_bits a (mem_seeded_basis hB)
    · exact seeded_bits a (mem_seeded_scale he hell)
    · exact x.gammaWords a _ he g hg w' hgw
  have h := x.searchCall .preprocess (by decide) a w .basic (.preprocess (scaleOf a rem) g)
    x.availOld x.fitOld trivial ⟨he, hg⟩ width (fun e => nomatch e)
    (enumSaved s.prices a w (kid a w) rem (wordsV bj.1.val) (gammaWords g))
    (by show _ ≤ 1 * page a.n a.S; rw [Nat.one_mul]; exact enumFits_of_cap s.prices w (kid a w) rem bwLen cap)
    L x.baseLimit
  refine esearch_stage x F pos le inc jBound (k := .preprocess) (by decide) (fun _ _ => rfl) rfl
    (Classical.choice (h.2 ())) h.1 trivial width cap (fun _ => Nat.zero_le _) ?_ ?_
  · intro g' hg'
    exact ⟨x.reducedWords a _ he g' ⟨g, hg, hg'⟩, gammaWords_cap g'⟩
  · intro g' hg'
    exact eroot_usim x F pos le inc jBound ⟨g, hg, hg'⟩

theorem egamma_usim {q : ℕ} (hq : PrimeAt a (scaleOf a rem) q) :
    USim (s.prices.window a) L
      (lowered (.seq (s.search .gamma)
        (Main.Image.whenLive (.seq (s.search .preprocess)
          (Main.Image.whenLive (.seq (s.search .root)
            (Main.Image.whenLive (.seq (s.search .firstTree)
              (Main.Image.whenLive (.seq (s.search .secondTree)
                (Main.Image.whenLive (s.invoke .terminal (by decide) s.terminalText))))))))))))
      (fun m => Owns w (journalRep s.prices a bj.2 ∗ F) m ∧
        EHome s.prices a w (kid a w) rem (wordsV bj.1.val) [(q : ℤ)] m)
      (opStage (ecosts a).gamma (gamma a.B q) gammaWords (Comp.pay 0 (Comp.pure bj)) fun g =>
        opStage (ecosts a).prep (preprocess s.base.image.reduction a.S (scaleOf a rem) g)
          gammaWords (Comp.pay 0 (Comp.pure bj)) fun g' =>
        opStage (ecosts a).root (root a.B g' (scaleOf a rem))
          (fun dz : GridData a.n × Enumeration.Vec a.n => gridWords dz.1 ++ wordsV dz.2)
          (Comp.pay 0 (Comp.pure bj)) fun dz =>
        opStage (ecosts a).first (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure bj)) fun xs =>
        opStage (ecosts a).second (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure bj)) fun ys =>
            let t := terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) dz.1 dz.2 xs ys
            Comp.pay (termTotalCost s.prices a (ecosts a).term t)
              (Comp.pure (shadowBest bj.1 t.processed,
                t.processed.foldl (fun acc o => acc.push a.B o.diff) bj.2)))
      (EDone s.prices a w F upper ((grid a).length - rem + 1) rem) := by
  have he := scaleOf_mem pos le
  have bwLen := wordsV_length bj.1.val
  have cap : ([(q : ℤ)] : List ℤ).length ≤ logCap a := by unfold logCap; simp; omega
  have width : ∀ w' ∈ wordsB a.B ++ [(q : ℤ)], bits w' ≤ payloadBits a := by
    intro w' hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with hB | hpw
    · exact seeded_bits a (mem_seeded_basis hB)
    · rw [hpw]; exact prime_word he hq
  have h := x.searchCall .gamma (by decide) a w .basic (.gamma q)
    x.availOld x.fitOld trivial ⟨_, he, hq⟩ width (fun e => nomatch e)
    (enumSaved s.prices a w (kid a w) rem (wordsV bj.1.val) [(q : ℤ)])
    (by show _ ≤ 1 * page a.n a.S; rw [Nat.one_mul]; exact enumFits_of_cap s.prices w (kid a w) rem bwLen cap)
    L x.baseLimit
  refine esearch_stage x F pos le inc jBound (k := .gamma) (by decide) (fun _ _ => rfl) rfl
    (Classical.choice (h.2 ())) h.1 rfl width cap (fun _ => Nat.zero_le _) ?_ ?_
  · intro g hg
    exact ⟨x.gammaWords a _ he g ⟨q, hq, hg⟩, gammaWords_cap g⟩
  · intro g hg
    exact eprep_usim x F pos le inc jBound ⟨q, hq, hg⟩

theorem etrial_usim {log : List ℤ} (cap : log.length ≤ logCap a) :
    USim (s.prices.window a) L (lowered s.scaleText)
      (fun m => Owns w (journalRep s.prices a bj.2 ∗ F) m ∧
        EHome s.prices a w (kid a w) rem (wordsV bj.1.val) log m)
      (opTrialE s.prices s.base.image.reduction a (ecosts a) (scaleOf a rem) bj)
      (EDone s.prices a w F upper ((grid a).length - rem + 1) rem) := by
  have he := scaleOf_mem pos le
  have bwLen := wordsV_length bj.1.val
  have width : ∀ w' ∈ wordsB a.B ++ wordsQ (scaleOf a rem), bits w' ≤ payloadBits a := by
    intro w' hw
    rcases List.mem_append.mp hw with hB | hell
    · exact seeded_bits a (mem_seeded_basis hB)
    · exact seeded_bits a (mem_seeded_scale he hell)
  have h := x.searchCall .prime (by decide) a w .basic (.prime (scaleOf a rem))
    x.availOld x.fitOld trivial he width (fun e => nomatch e)
    (enumSaved s.prices a w (kid a w) rem (wordsV bj.1.val) log)
    (by show _ ≤ 1 * page a.n a.S; rw [Nat.one_mul]; exact enumFits_of_cap s.prices w (kid a w) rem bwLen cap)
    L x.baseLimit
  have one : ∀ q : ℕ, ([(q : ℤ)] : List ℤ).length ≤ logCap a := by
    intro q; unfold logCap; simp; omega
  refine esearch_stage x F pos le inc jBound (k := .prime) (by decide) (fun _ _ => rfl) rfl
    (Classical.choice (h.2 ())) h.1 trivial width cap (fun _ => Nat.zero_le _) ?_ ?_
  · intro q hq
    refine ⟨?_, one q⟩
    intro w' hw
    obtain rfl := List.mem_singleton.mp hw
    exact prime_word he hq
  · intro q hq
    exact egamma_usim x F pos le inc jBound hq

end Stages
end LinftySVP.Layered.Enumeration.Impl.Basic
