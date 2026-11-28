import LinftySVP.Layered.Enumeration.Impl.Basic.Scale
import LinftySVP.Layered.Impl.Basic.Run

/-! Outer scale loop `USim`, uniform termination witness via `validJournal_finite`,
`LocalRow` refinement via `Sim.toRefines`, and the final `basicExport : BasicExport`. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Basic

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model
open Main.Impl.Kit Main.Impl.Compose Main.Impl.Basic
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical

/-! ## Loop invariant and `USim` for `s.basicText` -/

def LoopInvE (p : Prices) (a : Input) (w : Window) (F : HProp)
    (upper rem : ℕ) (bj : BJ a) (u : Memory) : Prop :=
  incumbent a bj.1 ∧
  bj.2.rows.length ≤ upper + ((grid a).length - rem) * Wcap a.n a.S ∧
  Owns w (journalRep p a bj.2 ∗ F) u ∧
  EHome p a w (kid a w) rem (wordsV bj.1.val) [] u ∧
  u 4 = (rem : ℤ)

theorem LoopInvE.ctl {p : Prices} {a : Input} {w : Window} {F : HProp}
    {upper rem : ℕ} {bj : BJ a} {v : Memory}
    (h : LoopInvE p a w F upper rem bj v) :
    LoopInvE p a w F upper rem bj (v.update Main.ctl 1) := by
  obtain ⟨inc, rlen, own, home, guard⟩ := h
  refine ⟨inc, rlen, own.ctl, home.ctl, ?_⟩
  have hctl : Main.ctl = 256 := rfl
  simpa [Finsupp.update_apply, hctl] using guard

theorem LoopInvE.unique {p : Prices} {a : Input} {w : Window} {F : HProp}
    {upper rem : ℕ} {bj₁ bj₂ : BJ a} {u : Memory}
    (h₁ : LoopInvE p a w F upper rem bj₁ u)
    (h₂ : LoopInvE p a w F upper rem bj₂ u) : bj₁ = bj₂ := by
  have hb : bj₁.1 = bj₂.1 := Subtype.ext (wordsV_injective
    (h₁.2.2.2.1.best_unique h₂.2.2.2.1 ((wordsV_length _).trans (wordsV_length _).symm)))
  have hj : bj₁.2 = bj₂.2 := journalRep_unique
    (holds_left (holds_right h₁.2.2.1)) (holds_left (holds_right h₂.2.2.1))
  exact Prod.ext hb hj

section Loop
variable {s : Image} {a : Input} {w : Window} {upper L : ℕ}
  (x : ECtx s a w upper L) (F : HProp)
include x

theorem ebody_usim {rem : ℕ} (pos : 0 < rem) (le : rem ≤ (grid a).length) (bj : BJ a) :
    USim (s.prices.window a) L (lowered (.seq s.scaleText (s.part .scaleNext)))
      (fun m => LoopInvE s.prices a w F upper rem bj m)
      (Comp.pay 18 (opTrialE s.prices s.base.image.reduction a (ecosts a) (scaleOf a rem) bj))
      (fun bj' u => LoopInvE s.prices a w F upper (rem - 1) bj' u) := by
  by_cases hpre : incumbent a bj.1 ∧
      bj.2.rows.length ≤ upper + ((grid a).length - rem) * Wcap a.n a.S
  · have trial := (etrial_usim x F pos le hpre.1 hpre.2 (logCap_zero a)).imp
      (Pre' := fun m => LoopInvE s.prices a w F upper rem bj m)
      (fun m h => ⟨h.2.2.1, h.2.2.2.1⟩) (fun _ _ _ h => h)
    rw [x.inst.2.1]
    have all := USim.bind (a := lowered s.scaleText) (b := lowered scaleNext) trial
      (fun y y' u h h' => h.unique h')
      (f := fun bj' => Comp.pay 18 (Comp.pure bj'))
      (post₂ := fun bj' u => LoopInvE s.prices a w F upper (rem - 1) bj' u) (by
        intro bj' _
        refine (USim.ofPath (L := L) bj'
          (out := fun u => LoopInvE s.prices a w F upper (rem - 1) bj' u) ?_).imp
          (fun _ h => h) (fun b'' u _ h => h.1 ▸ h.2)
        rintro mem ⟨binc, brlen, own, log, cap, home⟩
        obtain ⟨u, j, steps, cost, same, nxt, guard⟩ := enext_path x.hi x.wd x.fitOld
          rem _ log mem pos le (enumFits_of_cap s.prices w _ rem (wordsV_length _) cap) home
        have hstep_eq : (grid a).length - rem + 1 = (grid a).length - (rem - 1) := by omega
        rw [hstep_eq] at brlen
        exact ⟨u, j, steps, cost, binc, brlen, own.step same, nxt, guard⟩)
    rw [Main.Impl.Basic.bind_pay, Comp.bind_pure] at all
    exact all
  · exact USim.of_false fun mem h => hpre ⟨h.1, h.2.1⟩

theorem eloop_usim :
    ∀ (rem : ℕ), rem ≤ (grid a).length → ∀ bj : BJ a,
      USim (s.prices.window a) L
        (lowered (.whilePos 4 (.seq s.scaleText (s.part .scaleNext))))
        (fun m => LoopInvE s.prices a w F upper rem bj m)
        (opLoopE s.prices s.base.image.reduction a (ecosts a) 18
          ((grid a).drop ((grid a).length - rem)) bj)
        (fun bj' u => LoopInvE s.prices a w F upper 0 bj' u)
  | 0, _, bj => by
    rw [Nat.sub_zero, List.drop_length]
    refine (USim.whileDone (r := (4 : Fin 256)) (body := .seq s.scaleText (s.part .scaleNext)) bj
      (fun mem h => by change ¬0 < mem 4; rw [h.2.2.2.2]; simp) x.reg
      (fun mem h => by change bits (mem 4) ≤ _; rw [h.2.2.2.2]; exact Nat.zero_le _)).imp
      (fun _ h => h) ?_
    rintro bj' u _ ⟨rfl, v', hv, rfl⟩
    exact hv.ctl
  | rem + 1, le, bj => by
    have high : rem + 1 ≤ (s.prices.window a).hi := by
      have len := seeded_length a
      have room : w.ptr + (seeded a).length + 1 + (treeDepth a.n + 20) * page a.n a.S ≤ w.hi := x.fitOld.1
      have hiW := x.hi.trans (Image.windowBounds s.prices a).1
      omega
    rw [drop_scale (Nat.succ_pos rem) le]
    refine USim.whileMore (r := (4 : Fin 256)) (body := .seq s.scaleText (s.part .scaleNext))
      (fun mem h => by change 0 < mem 4; rw [h.2.2.2.2]; exact_mod_cast Nat.succ_pos rem) x.reg
      (fun mem h => by
        change bits (mem 4) ≤ _
        rw [h.2.2.2.2]
        exact Main.Impl.Leaf.address_word high)
      (ebody_usim x F (Nat.succ_pos rem) le bj)
      (fun y y' u h h' => h.unique h') ?_
    intro bj' _
    exact (eloop_usim rem (by omega) bj').imp
      (by rintro u ⟨v', hv, rfl⟩; exact hv.ctl) (fun _ _ _ h => h)

theorem estart_usim (j₀ : Journal a.n) (hj₀ : j₀.rows.length ≤ upper) :
    USim (s.prices.window a) L (lowered (s.part .scalesStart))
      (fun m => holds ((localPre w a (treeDepth a.n + 20) (seeded a ++ s.prices.handle a) ∗
        journalRep s.prices a j₀) ∗ F) m)
      (Comp.pay (estartCost a) (Comp.pure (initial a.B a.valid, j₀)))
      (fun bj u => bj = (initial a.B a.valid, j₀) ∧
        LoopInvE s.prices a w F upper (grid a).length (initial a.B a.valid, j₀) u) := by
  rw [x.inst.1]
  refine USim.ofPath (L := L) (initial a.B a.valid, j₀) ?_
  intro mem hm
  rw [sep_assoc] at hm
  have packed : holds (packet w (seeded a ++ s.prices.handle a) ∗ (journalRep s.prices a j₀ ∗ F)) mem :=
    holds_mono (sep_mono (fun _ h => h.2) (fun _ h => h)) hm
  obtain ⟨u, j, steps, cost, same, home, guard⟩ :=
    estart_path x.hi x.wd x.fit mem (packetData (holds_left packed))
  refine ⟨u, j, steps, cost, le_rfl, ?_, (Owns.ofPacket packed).step same, home, guard⟩
  simpa [Nat.sub_self] using hj₀

theorem efinish_usim (bj : BJ a) :
    USim (s.prices.window a) L (lowered (s.part .scalesEnd))
      (fun m => LoopInvE s.prices a w F upper 0 bj m)
      (Comp.pay 65 (Comp.pure bj.2.active))
      (fun S u => holds (resultRep s.prices a w (upper + basicCredit a) S ∗ F) u) := by
  rw [x.inst.2.2.1]
  refine (USim.ofPath (L := L) bj.2.active
    (out := fun u => holds (resultRep s.prices a w (upper + basicCredit a) bj.2.active ∗ F) u) ?_).imp
    (fun _ h => h) (fun S u _ h => h.1 ▸ h.2)
  rintro mem ⟨_, rlen, own, home, _⟩
  obtain ⟨u, j, steps, cost, same, pk⟩ := efinish_path x.hi x.fit _ [] mem home
  have hpk : holds (packet w (s.prices.handle a) ∗ (journalRep s.prices a bj.2 ∗ F)) u :=
    (own.step same).fill pk.packet
  rw [← sep_assoc] at hpk
  have hcredit : bj.2.rows.length ≤ upper + basicCredit a := by
    rw [Nat.sub_zero] at rlen
    have hmul : (grid a).length * Wcap a.n a.S ≤ basicCredit a :=
      Nat.mul_le_mul_right _ (scales_length a)
    omega
  refine ⟨u, j, steps, cost, holds_mono (sep_mono ?_ (fun _ hf => hf)) hpk⟩
  intro h hh
  obtain ⟨l, r, hl, hr, apart, rfl⟩ := hh
  exact ⟨l, r, hl, ⟨bj.2, hcredit, rfl, hr⟩, apart, rfl⟩

theorem erun_usim_journal (j₀ : Journal a.n) (ms : MinSet a.B)
    (hj₀ : j₀.rows.length ≤ upper) (hag : j₀.Agrees ms) :
    USim (s.prices.window a) L (lowered s.basicText)
      (fun m => holds ((localPre w a (treeDepth a.n + 20) (seeded a ++ s.prices.handle a) ∗
        journalRep s.prices a j₀) ∗ F) m)
      (budgeted (s.prices.basicFee a)
        ((basicReportsFrom s.base.image.reduction a.B a.valid ms).value.map fun r => r.minima.S))
      (fun S u => holds (resultRep s.prices a w (upper + basicCredit a) S ∗ F) u) := by
  have parts : USim (s.prices.window a) L
      (.seq (lowered (s.part .scalesStart))
        (.seq (lowered (.whilePos 4 (.seq s.scaleText (s.part .scaleNext))))
          (lowered (s.part .scalesEnd))))
      (fun m => holds ((localPre w a (treeDepth a.n + 20) (seeded a ++ s.prices.handle a) ∗
        journalRep s.prices a j₀) ∗ F) m)
      (opRunE s.prices s.base.image.reduction a (ecosts a) (estartCost a) 18 65 j₀)
      (fun S u => holds (resultRep s.prices a w (upper + basicCredit a) S ∗ F) u) := by
    unfold opRunE
    rw [Comp.bind_assoc]
    refine USim.bind (estart_usim x F j₀ hj₀) (fun y y' _ h h' => h.1.trans h'.1.symm) ?_
    intro bj₀ _
    refine USim.bind (mid := fun bj u => LoopInvE s.prices a w F upper 0 bj u)
      ?_ (fun y y' u h h' => h.unique h') (fun bj _ => efinish_usim x F bj)
    have at₀ := eloop_usim x F (grid a).length le_rfl bj₀
    rw [Nat.sub_self, List.drop_zero] at at₀
    exact at₀.imp (by rintro u ⟨rfl, h⟩; exact h) (fun _ _ _ h => h)
  have dom := opRunE_dominates x.cov x.res a j₀ ms hag
  have lowered_eq : lowered s.basicText =
      .seq (lowered (s.part .scalesStart))
        (.seq (lowered (.whilePos 4 (.seq s.scaleText (s.part .scaleNext))))
          (lowered (s.part .scalesEnd))) := rfl
  rw [lowered_eq]
  exact USim.weaken parts (fun _ h => h) dom.1 dom.2 (fun _ _ _ h => h)

end Loop

/-! ## Termination witness, `s.Row .basicCollect`, and `basicExport` -/

def EntryE (p : Prices) (a : Input) (w : Window) (ms : MinSet a.B) (upper : ℕ)
    (mem : Memory) : Prop :=
  ∃ _ : Unit, holds (localPre w a (treeDepth a.n + 20) (seeded a ++ p.handle a) ∗
    collection p a upper ms.S) mem

private theorem unpack_collection_entry {p : Prices} {a : Input} {w : Window}
    {ms : MinSet a.B} {upper : ℕ} {F : HProp} {mem : Memory}
    (hs : holds ((localPre w a (treeDepth a.n + 20) (seeded a ++ p.handle a) ∗
      collection p a upper ms.S) ∗ F) mem) :
    ∃ j₀ : Journal a.n, ValidJournal p a j₀ ∧ j₀.rows.length ≤ upper ∧ j₀.Agrees ms ∧
      holds ((localPre w a (treeDepth a.n + 20) (seeded a ++ p.handle a) ∗
        journalRep p a j₀) ∗ F) mem := by
  rw [collection_eq_liveCollection] at hs
  obtain ⟨d, l, f, ⟨lp, lg, hlp, ⟨j₀, hlen, hact, hrho, hj₀⟩, d1, e1⟩, hf, d2, e2⟩ := hs
  have hag : j₀.Agrees ms := ⟨hj₀.2.1.le, hrho, hact⟩
  exact ⟨j₀, validJournal_of_rep hj₀, hlen, hag, d, l, f, ⟨lp, lg, hlp, hj₀, d1, e1⟩, hf, d2, e2⟩

theorem eterminates (s : Image) (inst : basicCode.Installed s)
    (cov : Covers s.prices basicNeed) (res : ResourceBounds s.prices s.base)
    (searchCall : ∀ k : SearchSite, k ≠ .reportBudget →
      s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver k.original)
    (termCall : s.CallAt .terminal)
    (a : Input) (w : Window) (ms : MinSet a.B) (upper : ℕ)
    (ok : available s.prices s.base.image.reduction a w (.basic ms upper)) :
    ∃ K, Halts Main.ctl (lowered s.basicText) (EntryE s.prices a w ms upper) K := by
  by_cases fit : sized w a (treeDepth a.n + 20) (seeded a ++ s.prices.handle a)
  · have ctx : ECtx s a w upper s.limit :=
      ⟨inst, cov, res, ok.1, ok.2.1, ok.2.2, fit, le_rfl, searchCall, termCall⟩
    let Good : Journal a.n → Prop := fun j₀ =>
      ValidJournal s.prices a j₀ ∧ j₀.rows.length ≤ upper ∧ j₀.Agrees ms
    have hfin : { j₀ : Journal a.n | Good j₀ }.Finite :=
      (validJournal_finite s.prices a).subset fun _ h => h.1
    let fuelOf : Journal a.n → ℕ := fun j₀ =>
      if h : Good j₀ then (erun_usim_journal ctx emp j₀ ms h.2.1 h.2.2).choose else 0
    refine ⟨hfin.toFinset.sup fuelOf, fun st hEntry live => ?_⟩
    obtain ⟨_, hs0⟩ := hEntry
    have hs1 : holds ((localPre w a (treeDepth a.n + 20) (seeded a ++ s.prices.handle a) ∗
        collection s.prices a upper ms.S) ∗ emp) st.mem := by rwa [sep_emp]
    obtain ⟨j₀, hvj, hlen, hag, hmem⟩ := unpack_collection_entry hs1
    have hg : Good j₀ := ⟨hvj, hlen, hag⟩
    have hspec := (erun_usim_journal ctx emp j₀ ms hlen hag).choose_spec st hmem live
    have hle : (erun_usim_journal ctx emp j₀ ms hlen hag).choose ≤ hfin.toFinset.sup fuelOf := by
      have hmemFin : j₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hg
      simpa only [fuelOf, dite_eq_left hg] using Finset.le_sup (f := fuelOf) hmemFin
    exact hspec.2.mono hle
  · refine ⟨0, fun st hEntry _ => ?_⟩
    obtain ⟨_, hmem⟩ := hEntry
    obtain ⟨d, hd⟩ := holds_left hmem
    exact (fit hd.1).elim

def basicLocalRow (s : Image) (inst : basicCode.Installed s)
    (cov : Covers s.prices basicNeed) (res : ResourceBounds s.prices s.base)
    (searchCall : ∀ k : SearchSite, k ≠ .reportBudget →
      s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver k.original)
    (termCall : s.CallAt .terminal) :
    s.LocalRow .basicCollect s.basicText where
  certificate a w q ok := match q with
    | .basic ms upper =>
      let ht := eterminates s inst cov res searchCall termCall a w ms upper ok
      ⟨canon ht.choose_spec, ht.choose, fun _ _ => le_rfl⟩
  refines a w q ok L hl := by
    cases q with
    | basic ms upper =>
      let ht := eterminates s inst cov res searchCall termCall a w ms upper ok
      apply Sim.toRefines ht.choose_spec
      · intro _ mem hm
        exact ⟨(), hm⟩
      · intro S mem hm
        obtain ⟨d, j, _, hact, hj⟩ := holds_right hm
        exact (readCollection_of_journal s.prices a j mem ⟨d, hj⟩).trans hact
      · intro _ st F hs live
        obtain ⟨j₀, _, hlen, hag, hmem⟩ := unpack_collection_entry hs
        have fit : sized w a (treeDepth a.n + 20) (seeded a ++ s.prices.handle a) := by
          obtain ⟨d, hd⟩ := holds_left (holds_left hmem)
          exact hd.1
        have ctx : ECtx s a w upper L :=
          ⟨inst, cov, res, ok.1, ok.2.1, ok.2.2, fit, hl, searchCall, termCall⟩
        exact (erun_usim_journal ctx F j₀ ms hlen hag).choose_spec st hmem live |>.1

def basicRow (s : Image) (inst : basicCode.Installed s)
    (cov : Covers s.prices basicNeed) (res : ResourceBounds s.prices s.base)
    (searchCall : ∀ k : SearchSite, k ≠ .reportBudget →
      s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver k.original)
    (termCall : s.CallAt .terminal) : s.Row .basicCollect :=
  basicLocalRow s inst cov res searchCall termCall

def basicExport : BasicExport where
  code := basicCode
  need := basicNeed
  row := basicRow

end LinftySVP.Layered.Enumeration.Impl.Basic
