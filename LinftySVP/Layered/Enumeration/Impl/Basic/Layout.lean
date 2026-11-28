import LinftySVP.Layered.Enumeration.Impl.Basic.Code
import LinftySVP.Layered.Impl.Basic.Layout

/-! Spill-page layout with the 6-word handle prefix, window-lifting for `Steps`,
uniqueness and finiteness of `journalRep`, and `USim` call bridges on the global
window `p.window a` for both legacy search sites and `.terminal`. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Basic

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model
open Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Leaf.Copy (Stored)
open Implementation (rationalInfNorm)
open scoped Classical

/-! ## Lifting deterministic `Steps` to a larger window -/

theorem liftSteps {w W : Window} {t : Text} {m u : Memory} {k : ℕ}
    (h : Steps w t m u k) (hi : w.hi ≤ W.hi) (width : w.width ≤ W.width) :
    Steps W t m u k := by
  intro s hs
  obtain ⟨z, zmem, zpc, zlive, span⟩ := h s hs
  refine ⟨z, zmem, zpc, zlive, fun prog live placed L place => ?_⟩
  have sp := span prog live placed L place
  have ab : addressBits (max w.hi L) ≤ addressBits (max W.hi L) :=
    Nat.size_le_size (max_le_max_right L hi)
  have wb : (w.env L).width ≤ (W.env L).width :=
    Nat.add_le_add_right (Nat.add_le_add width ab) 2
  have pr : w.unit L ≤ W.unit L := by
    unfold Window.unit Layered.price
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ab) 1)
      (Nat.pow_le_pow_left (Nat.add_le_add_right wb 1) 2)
  exact ⟨sp.run, sp.prefix.mono hi wb,
    sp.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k pr) _)⟩

/-! ## Enumeration spill-page layout -/

def enumSaved (p : Prices) (a : Input) (w c : Window) (rem : ℕ) (bw log : List ℤ) : List ℤ :=
  p.handle a ++ savedWords a w c rem bw log

theorem enumSaved_length (p : Prices) (a : Input) (w c : Window) (rem : ℕ) (bw log : List ℤ) :
    (enumSaved p a w c rem bw log).length = 11 + bw.length + log.length := by
  rw [enumSaved, List.length_append, savedWords_length]
  have hh : (p.handle a).length = 6 := rfl
  omega

theorem enumPage_room (a : Input) : 12 + 2 * a.n + logCap a ≤ page a.n a.S := by
  have h := packet_capacity a.n a.S
  simp only [packetPadding, bootstrapWords, Nat.add_mul, Nat.mul_assoc] at h
  unfold logCap
  omega

theorem enumFits_of_cap (p : Prices) {a : Input} (w c : Window) (rem : ℕ) {bw log : List ℤ}
    (bwLen : bw.length = 2 * a.n) (cap : log.length ≤ logCap a) :
    (enumSaved p a w c rem bw log).length + 1 ≤ page a.n a.S := by
  have hr := enumPage_room a
  rw [enumSaved_length, bwLen]
  omega

structure EHome (p : Prices) (a : Input) (w c : Window) (rem : ℕ) (bw log : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = w.hi
  parent : Stored m w.ptr (((seeded a).length : ℤ) :: seeded a)
  handle : Stored m (w.ptr + (seeded a).length + 1) (p.handle a)
  saved : Stored m (w.ptr + (seeded a).length + 7) (savedWords a w c rem bw log)

theorem EHome.fullSaved {p : Prices} {a : Input} {w c : Window} {rem : ℕ} {bw log : List ℤ}
    {m : Memory} (h : EHome p a w c rem bw log m) :
    Stored m (w.ptr + (seeded a).length + 1) (enumSaved p a w c rem bw log) := by
  unfold enumSaved
  apply stored_append.mpr
  refine ⟨h.handle, ?_⟩
  have hh : (p.handle a).length = 6 := rfl
  rw [hh, show w.ptr + (seeded a).length + 1 + 6 = w.ptr + (seeded a).length + 7 by omega]
  exact h.saved

theorem EHome.ofFullSaved {p : Prices} {a : Input} {w c : Window} {rem : ℕ} {bw log : List ℤ}
    {m : Memory} (base : m 0 = w.ptr) (brk : m 1 = 257) (top : m 2 = w.hi)
    (parent : Stored m w.ptr (((seeded a).length : ℤ) :: seeded a))
    (full : Stored m (w.ptr + (seeded a).length + 1) (enumSaved p a w c rem bw log)) :
    EHome p a w c rem bw log m := by
  obtain ⟨hh, hs⟩ := stored_append.mp full
  have hlen : (p.handle a).length = 6 := rfl
  rw [hlen, show w.ptr + (seeded a).length + 1 + 6 = w.ptr + (seeded a).length + 7 by omega] at hs
  exact ⟨base, brk, top, parent, hh, hs⟩

theorem EHome.ctl {p : Prices} {a : Input} {w c : Window} {rem : ℕ} {bw log : List ℤ}
    {v : Memory} (h : EHome p a w c rem bw log v) :
    EHome p a w c rem bw log (v.update Main.ctl 1) := by
  have above := w.above
  have hctl : Main.ctl = 256 := rfl
  have keep : ∀ i, i ≠ 256 → (v.update Main.ctl 1) i = v i := fun i hi => by
    simp [Finsupp.update_apply, hctl, hi]
  refine ⟨(keep 0 (by decide)).trans h.base, (keep 1 (by decide)).trans h.brk,
    (keep 2 (by decide)).trans h.top, ?_, ?_, ?_⟩
  · intro i hi; rw [keep _ (by omega)]; exact h.parent i hi
  · intro i hi; rw [keep _ (by omega)]; exact h.handle i hi
  · intro i hi; rw [keep _ (by omega)]; exact h.saved i hi

theorem EHome.best_unique {p : Prices} {a : Input} {w c : Window} {rem rem' : ℕ}
    {bw bw' log log' : List ℤ} {u : Memory}
    (h : EHome p a w c rem bw log u) (h' : EHome p a w c rem' bw' log' u)
    (len : bw.length = bw'.length) : bw = bw' := by
  apply List.ext_getElem len
  intro i h₁ h₂
  have at₁ : 5 + i < (savedWords a w c rem bw log).length := by rw [savedWords_length]; omega
  have at₂ : 5 + i < (savedWords a w c rem' bw' log').length := by rw [savedWords_length]; omega
  have e₁ : (savedWords a w c rem bw log)[5 + i] = bw[i] := by
    unfold savedWords at at₁ ⊢
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp
  have e₂ : (savedWords a w c rem' bw' log')[5 + i] = bw'[i] := by
    unfold savedWords at at₂ ⊢
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp
  rw [← e₁, ← e₂, ← (h.saved (5 + i) at₁), ← (h'.saved (5 + i) at₂)]

/-! ## `journalRep` domain, uniqueness, and finiteness -/

theorem journalRep_low_none {p : Prices} {a : Input} {j : Journal a.n} {h : Layered.Heap}
    (hj : journalRep p a j h) {i : ℕ} (hi : i < 258) : h i = none := by
  have hlo : 258 ≤ p.logBase a := by unfold Prices.logBase cap; omega
  obtain ⟨_, _, _, _, l, r, hl, ⟨u, rfl⟩, _, rfl⟩ := hj
  rw [show l = _ from hl]
  simp [Layered.Heap.slice, cellRange, Finset.mem_Ico, show ¬(p.logBase a ≤ i) by omega,
    show ¬(p.logBase a + 4 + 3 * a.n * j.rows.length ≤ i) by omega]

private theorem stored_chunk {α : Type} {m : Memory} {k : ℕ} (f : α → List ℤ)
    (len : ∀ x, (f x).length = k) (xs : List α) (b i : ℕ) (hi : i < xs.length)
    (stored : Stored m b (xs.flatMap f)) :
    Stored m (b + i * k) (f xs[i]) := by
  induction xs generalizing b i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simpa using (stored_append.mp (by simpa [List.flatMap_cons] using stored)).1
    | succ i =>
      have rest := (stored_append.mp (by simpa [List.flatMap_cons] using stored)).2
      rw [len] at rest
      simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih (b + k) i (by simpa using hi) rest

theorem journalRep_unique {p : Prices} {a : Input} {j₁ j₂ : Journal a.n} {m : Memory}
    (h₁ : holds (journalRep p a j₁) m) (h₂ : holds (journalRep p a j₂) m) : j₁ = j₂ := by
  obtain ⟨d₁, _, _, _, _, lay₁⟩ := h₁
  obtain ⟨d₂, _, _, _, _, lay₂⟩ := h₂
  have arr₁ := holds_left (show holds _ m from ⟨d₁, lay₁⟩)
  have arr₂ := holds_left (show holds _ m from ⟨d₂, lay₂⟩)
  let hd₁ : List ℤ := [(j₁.first : ℤ), (j₁.rows.length : ℤ)] ++ wordsQ j₁.rho
  let hd₂ : List ℤ := [(j₂.first : ℤ), (j₂.rows.length : ℤ)] ++ wordsQ j₂.rho
  have st₁ : Stored m (p.logBase a) (hd₁ ++ j₁.rows.flatMap (recordWords a)) :=
    fun i hi => holds_read arr₁ (fun _ h => array_value h hi)
  have st₂ : Stored m (p.logBase a) (hd₂ ++ j₂.rows.flatMap (recordWords a)) :=
    fun i hi => holds_read arr₂ (fun _ h => array_value h hi)
  obtain ⟨sh₁, sr₁⟩ := stored_append.mp st₁
  obtain ⟨sh₂, sr₂⟩ := stored_append.mp st₂
  have hlen₁ : hd₁.length = 4 := by simp [hd₁, wordsQ]
  have hlen₂ : hd₂.length = 4 := by simp [hd₂, wordsQ]
  rw [hlen₁] at sr₁
  rw [hlen₂] at sr₂
  have hhd_eq : hd₁ = hd₂ := by
    apply List.ext_getElem (hlen₁.trans hlen₂.symm)
    intro i hi₁ hi₂
    exact (sh₁ i hi₁).symm.trans (sh₂ i hi₂)
  simp only [hd₁, hd₂, wordsQ, List.cons_append, List.nil_append, List.cons.injEq] at hhd_eq
  obtain ⟨hfirstZ, hlenZ, hnum, hden, _⟩ := hhd_eq
  have hfirst : j₁.first = j₂.first := Int.ofNat.inj hfirstZ
  have hrho : j₁.rho = j₂.rho := wordsQ_injective (by simp [wordsQ, hnum, hden])
  have stride : ∀ v : Enumeration.Vec a.n, (recordWords a v).length = 3 * a.n := fun v => by
    simp [recordWords, wordsV_length]; omega
  have hrows : j₁.rows = j₂.rows := by
    apply List.ext_getElem (Int.ofNat.inj hlenZ)
    intro i hi₁ hi₂
    have c₁ := (stored_append.mp (stored_chunk (recordWords a) stride j₁.rows _ i hi₁ sr₁)).1
    have c₂ := (stored_append.mp (stored_chunk (recordWords a) stride j₂.rows _ i hi₂ sr₂)).1
    apply wordsV_injective
    apply List.ext_getElem ((wordsV_length _).trans (wordsV_length _).symm)
    intro t ht₁ ht₂
    exact (c₁ t ht₁).symm.trans (c₂ t ht₂)
  cases j₁; cases j₂
  simp_all

def ValidJournal (p : Prices) (a : Input) (j : Journal a.n) : Prop :=
  j.rows.length ≤ p.slots a ∧ j.first < j.rows.length ∧
  (∀ v ∈ j.rows, WordBound a (wordsV v)) ∧
  ∀ v ∈ j.active, rationalInfNorm v = j.rho

theorem validJournal_of_rep {p : Prices} {a : Input} {j : Journal a.n} {h : Layered.Heap}
    (hj : journalRep p a j h) : ValidJournal p a j :=
  ⟨hj.1, hj.2.1, fun v hv => (hj.2.2.1 v hv).2.2.1, hj.2.2.2.1⟩

private theorem list_len_finite {α : Type*} {S : Set α} (hS : S.Finite) :
    ∀ k : ℕ, { xs : List α | xs.length = k ∧ ∀ x ∈ xs, x ∈ S }.Finite
  | 0 => (Set.finite_singleton []).subset fun xs h => by
      cases xs with
      | nil => rfl
      | cons _ _ => simp at h
  | k + 1 => ((hS.prod (list_len_finite hS k)).image (fun p : α × List α => p.1 :: p.2)).subset
      fun xs h => by
        cases xs with
        | nil => simp at h
        | cons x xs =>
          exact ⟨(x, xs), ⟨h.2 x List.mem_cons_self,
            ⟨by simpa using h.1, fun y hy => h.2 y (List.mem_cons_of_mem _ hy)⟩⟩, rfl⟩

theorem validJournal_finite (p : Prices) (a : Input) :
    { j : Journal a.n | ValidJournal p a j }.Finite := by
  let B := payloadBits a
  have hZ : { z : ℤ | bits z ≤ B }.Finite := by
    apply (Set.finite_Icc (-(2 ^ B : ℤ)) (2 ^ B : ℤ)).subset
    intro z hz
    have habsZ : |(z : ℤ)| < (2 : ℤ) ^ B := by
      have h1 : (z.natAbs : ℤ) < (2 : ℤ) ^ B := by exact_mod_cast (Nat.size_le.mp hz)
      simpa only [Int.natCast_natAbs] using h1
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habsZ
    exact ⟨hlo.le, hhi.le⟩
  have hV : { v : Enumeration.Vec a.n | WordBound a (wordsV v) }.Finite := by
    apply Set.Finite.of_finite_image (f := wordsV) _ (wordsV_injective.injOn)
    apply (list_len_finite hZ (2 * a.n)).subset
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨wordsV_length v, hv⟩
  have hRows : { rows : List (Enumeration.Vec a.n) |
      rows.length ≤ p.slots a ∧ ∀ v ∈ rows, WordBound a (wordsV v) }.Finite := by
    apply ((Finset.finite_toSet (Finset.range (p.slots a + 1))).biUnion
      fun k _ => list_len_finite hV k).subset
    intro rows h
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le h.1)))
      ⟨rfl, h.2⟩
  let P := { rows : List (Enumeration.Vec a.n) |
      rows.length ≤ p.slots a ∧ ∀ v ∈ rows, WordBound a (wordsV v) } ×ˢ
    (↑(Finset.range (p.slots a)) : Set ℕ)
  let mkJ : List (Enumeration.Vec a.n) × ℕ → Journal a.n := fun rf =>
    ⟨rf.1, rf.2, if h : rf.2 < rf.1.length then rationalInfNorm rf.1[rf.2] else 0⟩
  apply ((hRows.prod (Finset.finite_toSet _)).image mkJ).subset
  intro j ⟨hlen, hlt, hwb, hact⟩
  refine ⟨(j.rows, j.first), ⟨⟨hlen, hwb⟩,
    Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt.trans_le hlen))⟩, ?_⟩
  have hmem_drop : j.rows[j.first] ∈ j.rows.drop j.first := by
    have h0 : 0 < (j.rows.drop j.first).length := by simp; omega
    have heq : (j.rows.drop j.first)[0] = j.rows[j.first] := by simp
    rw [← heq]
    exact List.getElem_mem h0
  have hrho : rationalInfNorm j.rows[j.first] = j.rho := hact _ (List.mem_toFinset.mpr hmem_drop)
  cases j
  simp only [mkJ] at hlt hrho ⊢
  rw [dite_eq_left hlt, hrho]

/-! ## Global-window `USim` call bridges -/

private theorem exchange_sep (P Q R : HProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by
  rw [sep_assoc, sep_comm Q R, ← sep_assoc]

theorem staged_absorb_journal {w c : Window} {X P J : HProp}
    (low : ∀ r, J r → ∀ i < 258, r i = none) :
    staged w c (X ∗ P) ∗ J ⊢ₕ staged w c ((X ∗ J) ∗ P) := by
  rintro _ ⟨l, r, ⟨h7, h8, h0, hXP⟩, hJ, apart, rfl⟩
  have r0 := low r hJ 0 (by decide)
  have r8 := low r hJ 8 (by decide)
  refine ⟨by simp [h7, low r hJ 7 (by decide)], by simp [h8, r8], by simp [h0, r0], ?_⟩
  rw [ ← exchange_sep]
  refine ⟨Function.update l 0 (some (c.ptr : ℤ)), r, hXP, hJ, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst hi; exact Or.inr r0
    · simpa [Function.update_of_ne hi] using apart i
  · funext i
    by_cases hi : i = 0 <;> simp [hi, r0]

theorem resumed_extract_journal {w c : Window} {Y P J : HProp}
    (low : ∀ r, J r → ∀ i < 258, r i = none) :
    resumed .round w c ((Y ∗ J) ∗ P) ⊢ₕ resumed .round w c (Y ∗ P) ∗ J := by
  rintro h ⟨⟨h0, hYJP⟩, flag, h3, hsign⟩
  rw [← exchange_sep] at hYJP
  obtain ⟨u, r, hYP, hJ, apart, hu⟩ := hYJP
  have r0 := low r hJ 0 (by decide)
  have r3 := low r hJ 3 (by decide)
  have u0 : u 0 = some (c.ptr : ℤ) := by
    have at0 := congrFun hu 0
    simpa [r0] using at0.symm
  let l := Function.update u 0 (some (w.ptr : ℤ))
  have hl_upd : Function.update l 0 (some (c.ptr : ℤ)) = u := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [l, u0]
    · simp [l, Function.update_of_ne hi]
  have hl3 : l 3 = some flag := by
    have at3 := congrFun hu 3
    simp only [Function.update_of_ne (by decide : (3 : ℕ) ≠ 0), r3, Option.or_none] at at3
    simpa [l] using at3.symm.trans h3
  refine ⟨l, r, ⟨⟨by simp [l], hl_upd.symm ▸ hYP⟩, flag, hl3,
    ⟨fun _ => Or.inl rfl, fun _ => (hsign.mpr (Or.inl rfl))⟩⟩, hJ, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst hi; exact Or.inr r0
    · simpa [l, Function.update_of_ne hi] using apart i
  · funext i
    by_cases hi : i = 0
    · subst hi; simp [l, r0, h0]
    · have ati := congrFun hu i
      simpa [l, Function.update_of_ne hi] using ati

/-- Call a legacy search site lifted to global window `W`, preserving `Owns w F`. -/
theorem call_global_usim {W w c : Window} {ps : List ℤ} {pg : ℕ} (g : Geometry w c ps pg)
    {site : Main.Site} {t : Text} {L : ℕ} {ys saved : List ℤ} {X : HProp}
    {model : Comp (List ℤ)} {dec : Memory → List ℤ}
    (comp : Component t ⟨Unit, List ℤ, fun _ => staged w c (X ∗ Parked w c ps saved),
      fun y => resumed site w c (packet c y ∗ Parked w c ps saved), dec, fun _ => model⟩ W L)
    (child : ∀ h, packet c ys h → X h) (room : saved.length + 1 ≤ pg)
    (nonempty : ∀ y ∈ model.value.support, y ≠ []) (F : HProp) :
    USim W L (lowered t) (fun m => Owns w F m ∧ Staged w c ps saved ys m) model
      (fun y u => Owns w F u ∧ Resumed w c site ps saved y u) := by
  refine USim.ofFramed comp () ?_
  intro m hm
  refine ⟨Gap w c ps saved.length m ∗ F, ?_, ?_⟩
  · have h := hm.1.fill (staged_heap g room hm.2 child)
    rwa [sep_assoc] at h
  · intro y hy u hu
    exact resumed_raw g (nonempty y hy) room hu

/-- Marshal, call and read back on global window `W` with local footprint `w`. -/
theorem invoke_global_usim {W w c : Window} {ps : List ℤ} {pg : ℕ} (g : Geometry w c ps pg)
    {site : Main.Site} {prep callee recv : Text} {cP cR L : ℕ} {ys saved : List ℤ}
    {X : HProp} {N : Comp (List ℤ)} {dec : Memory → List ℤ}
    (comp : Component callee ⟨Unit, List ℤ, fun _ => staged w c (X ∗ Parked w c ps saved),
      fun y => resumed site w c (packet c y ∗ Parked w c ps saved), dec,
      fun _ => (costed enterOps ()).bind fun _ => N.bind fun y => costed leaveOps y⟩ W L)
    (child : ∀ h, packet c ys h → X h) (room : saved.length + 1 ≤ pg)
    (nonempty : ∀ y ∈ N.value.support, y ≠ [])
    {Entry : Memory → Prop} {Post : List ℤ → Memory → Prop}
    (prepare : ∀ mem, Entry mem → ∃ u j, Steps W prep mem u j ∧ j ≤ cP ∧
      SameOutside (footprint w) mem u ∧ Staged w c ps saved ys u)
    (receive : ∀ y ∈ N.value.support, ∀ u, Resumed w c site ps saved y u →
      ∃ u' j, Steps W recv u u' j ∧ j ≤ cR ∧ SameOutside (footprint w) u u' ∧ Post y u')
    (F : HProp) :
    USim W L (lowered (.seq prep (.seq callee recv))) (fun mem => Owns w F mem ∧ Entry mem)
      (Comp.pay (cP + cR + 13) N) (fun y u => Owns w F u ∧ Post y u) := by
  have wrapped : ∀ y, y ∈ ((costed enterOps ()).bind fun _ =>
      N.bind fun y => costed leaveOps y).value.support → y ∈ N.value.support := by
    intro y hy
    rwa [wrap_eq, Comp.value_pay] at hy
  have first : USim W L (lowered prep) (fun mem => Owns w F mem ∧ Entry mem)
      (Comp.pay cP (Comp.pure ())) (fun _ u => Owns w F u ∧ Staged w c ps saved ys u) := by
    refine (USim.ofPath (L := L) () (out := fun u => Owns w F u ∧ Staged w c ps saved ys u) ?_).imp
      (fun _ h => h) (fun _ u _ h => h.2)
    intro mem hm
    obtain ⟨u, j, steps, le, same, stg⟩ := prepare mem hm.2
    exact ⟨u, j, steps, le, hm.1.step same, stg⟩
  have second := call_global_usim g comp child room (fun y hy => nonempty y (wrapped y hy)) F
  have third : ∀ y ∈ N.value.support, USim W L (lowered recv)
      (fun u => Owns w F u ∧ Resumed w c site ps saved y u) (Comp.pay cR (Comp.pure y))
      (fun y' u => Owns w F u ∧ Post y' u) := by
    intro y hy
    refine (USim.ofPath (L := L) y (out := fun u => Owns w F u ∧ Post y u) ?_).imp
      (fun _ h => h) (fun y' u _ h => h.1 ▸ h.2)
    intro mem hm
    obtain ⟨u, j, steps, le, same, good⟩ := receive y hy mem hm.2
    exact ⟨u, j, steps, le, hm.1.step same, good⟩
  have all : USim W L (.seq (lowered prep) (.seq (lowered callee) (lowered recv)))
      (fun mem => Owns w F mem ∧ Entry mem)
      ((Comp.pay cP (Comp.pure ())).bind fun _ => ((costed enterOps ()).bind fun _ =>
        N.bind fun y => costed leaveOps y).bind fun y => Comp.pay cR (Comp.pure y))
      (fun y u => Owns w F u ∧ Post y u) :=
    USim.bind first (fun _ _ _ _ _ => rfl) fun _ _ =>
      USim.bind second (fun y y' u h h' => h.2.unique h'.2) fun y hy => third y (wrapped y hy)
  have model : ((Comp.pay cP (Comp.pure ())).bind fun _ => ((costed enterOps ()).bind fun _ =>
      N.bind fun y => costed leaveOps y).bind fun y => Comp.pay cR (Comp.pure y)) =
      Comp.pay (cP + cR + 13) N := by
    rw [Comp.pay_pure_bind, wrap_eq, pay_bind, bind_pay, Comp.bind_pure, Comp.pay_pay, Comp.pay_pay]
    congr 1
    omega
  rw [← model]
  exact all

/-- Call `.terminal` on global window `W`, advancing `journalRep p a j` to `journalRep p a j'`. -/
theorem invoke_term_usim {p : Prices} {a : Input} {W w c : Window} {ps : List ℤ} {pg : ℕ}
    (g : Geometry w c ps pg) {j j' : Journal a.n}
    {prep callee recv : Text} {cP cR L : ℕ} {ys saved : List ℤ}
    {X : HProp} {N : Comp (List ℤ)} {dec : Memory → List ℤ}
    (comp : Component callee ⟨Unit, List ℤ,
      fun _ => staged w c ((X ∗ journalRep p a j) ∗ Image.callFrame w c ps saved),
      fun y => resumed .round w c ((packet c y ∗ journalRep p a j') ∗ Image.callFrame w c ps saved),
      dec, fun _ => (costed enterOps ()).bind fun _ => N.bind fun y => costed leaveOps y⟩ W L)
    (child : ∀ h, packet c ys h → X h) (room : saved.length + 1 ≤ pg)
    (nonempty : ∀ y ∈ N.value.support, y ≠ [])
    {Entry : Memory → Prop} {Post : List ℤ → Memory → Prop}
    (prepare : ∀ mem, Entry mem → ∃ u k, Steps W prep mem u k ∧ k ≤ cP ∧
      SameOutside (footprint w) mem u ∧ Staged w c ps saved ys u)
    (receive : ∀ y ∈ N.value.support, ∀ u, Resumed w c .round ps saved y u →
      ∃ u' k, Steps W recv u u' k ∧ k ≤ cR ∧ SameOutside (footprint w) u u' ∧ Post y u')
    (F : HProp) :
    USim W L (lowered (.seq prep (.seq callee recv)))
      (fun mem => Owns w (journalRep p a j ∗ F) mem ∧ Entry mem)
      (Comp.pay (cP + cR + 13) N)
      (fun y u => Owns w (journalRep p a j' ∗ F) u ∧ Post y u) := by
  have wrapped : ∀ y, y ∈ ((costed enterOps ()).bind fun _ =>
      N.bind fun y => costed leaveOps y).value.support → y ∈ N.value.support := by
    intro y hy
    rwa [wrap_eq, Comp.value_pay] at hy
  have first : USim W L (lowered prep)
      (fun mem => Owns w (journalRep p a j ∗ F) mem ∧ Entry mem)
      (Comp.pay cP (Comp.pure ()))
      (fun _ u => Owns w (journalRep p a j ∗ F) u ∧ Staged w c ps saved ys u) := by
    refine (USim.ofPath (L := L) ()
      (out := fun u => Owns w (journalRep p a j ∗ F) u ∧ Staged w c ps saved ys u) ?_).imp
      (fun _ h => h) (fun _ u _ h => h.2)
    intro mem hm
    obtain ⟨u, k, steps, le, same, stg⟩ := prepare mem hm.2
    exact ⟨u, k, steps, le, hm.1.step same, stg⟩
  have second : USim W L (lowered callee)
      (fun m => Owns w (journalRep p a j ∗ F) m ∧ Staged w c ps saved ys m)
      ((costed enterOps ()).bind fun _ => N.bind fun y => costed leaveOps y)
      (fun y u => Owns w (journalRep p a j' ∗ F) u ∧ Resumed w c .round ps saved y u) := by
    refine USim.ofFramed comp () ?_
    intro m hm
    refine ⟨Gap w c ps saved.length m ∗ F, ?_, ?_⟩
    · have h0 := hm.1.fill (staged_heap g room hm.2 child)
      -- h0 : holds ((staged w c (X ∗ Parked) ∗ Gap) ∗ (journalRep j ∗ F)) m
      have h1 : (staged w c (X ∗ Parked w c ps saved) ∗ Gap w c ps saved.length m) ∗
          (journalRep p a j ∗ F) =
          (staged w c (X ∗ Parked w c ps saved) ∗ journalRep p a j) ∗
          (Gap w c ps saved.length m ∗ F) := by
        simp only [sep_assoc, sep_left_comm, sep_comm]
      rw [h1] at h0
      exact holds_mono (sep_mono
        (staged_absorb_journal (fun _ hr _ hi => journalRep_low_none hr hi))
        (fun _ hf => hf)) h0
    · intro y hy u hu
      have h1 := holds_mono (sep_mono
        (resumed_extract_journal (fun _ hr _ hi => journalRep_low_none hr hi))
        (fun _ hf => hf)) hu
      change holds ((resumed .round w c (packet c y ∗ Parked w c ps saved) ∗ journalRep p a j') ∗
        (Gap w c ps saved.length m ∗ F)) u at h1
      have h2 : (resumed .round w c (packet c y ∗ Parked w c ps saved) ∗ journalRep p a j') ∗
          (Gap w c ps saved.length m ∗ F) =
          resumed .round w c (packet c y ∗ Parked w c ps saved) ∗
          (Gap w c ps saved.length m ∗ (journalRep p a j' ∗ F)) := by
        simp only [sep_assoc, sep_left_comm, sep_comm]
      rw [h2] at h1
      exact resumed_raw g (nonempty y (wrapped y hy)) room h1
  have third : ∀ y ∈ N.value.support, USim W L (lowered recv)
      (fun u => Owns w (journalRep p a j' ∗ F) u ∧ Resumed w c .round ps saved y u)
      (Comp.pay cR (Comp.pure y))
      (fun y' u => Owns w (journalRep p a j' ∗ F) u ∧ Post y' u) := by
    intro y hy
    refine (USim.ofPath (L := L) y
      (out := fun u => Owns w (journalRep p a j' ∗ F) u ∧ Post y u) ?_).imp
      (fun _ h => h) (fun y' u _ h => h.1 ▸ h.2)
    intro mem hm
    obtain ⟨u, k, steps, le, same, good⟩ := receive y hy mem hm.2
    exact ⟨u, k, steps, le, hm.1.step same, good⟩
  have all := USim.bind first (fun _ _ _ _ _ => rfl) fun _ _ =>
    USim.bind second (fun y y' u h h' => h.2.unique h'.2) fun y hy => third y (wrapped y hy)
  have model : ((Comp.pay cP (Comp.pure ())).bind fun _ => ((costed enterOps ()).bind fun _ =>
      N.bind fun y => costed leaveOps y).bind fun y => Comp.pay cR (Comp.pure y)) =
      Comp.pay (cP + cR + 13) N := by
    rw [Comp.pay_pure_bind, wrap_eq, pay_bind, bind_pay, Comp.bind_pure, Comp.pay_pay, Comp.pay_pay]
    congr 1
    omega
  rw [← model]
  exact all

end LinftySVP.Layered.Enumeration.Impl.Basic
