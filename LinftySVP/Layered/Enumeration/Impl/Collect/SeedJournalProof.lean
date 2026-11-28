import LinftySVP.Layered.Enumeration.Impl.Collect.Seed

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf
open Main.Impl.Leaf.Copy (Stored)
open Implementation (rationalInfNorm)
open scoped Classical
open private seedReadback from LinftySVP.Layered.Enumeration.Impl.Collect.Seed

private theorem seedHeaderAndVectorCore {W : Window} {a : Input} {b src : ℕ} {m : Memory}
    (x : Vec a.n) (rho : ℚ)
    (srcLo : 257 < src) (srcHi : src + 2 * a.n ≤ b)
    (bLo : 257 < b) (bHi : b + 4 + 3 * a.n ≤ W.hi)
    (one : m 4 = 1) (zero : m 5 = 0) (four : m 142 = 4) (log : m 113 = b)
    (r114 : m 114 = (2 * a.n : ℕ)) (r116 : m 116 = src)
    (num : m 23 = rho.num) (den : m 24 = rho.den)
    (numW : bits rho.num ≤ (W.env 0).width) (denW : addressBits rho.den ≤ (W.env 0).width)
    (vecData : Stored m src (wordsV x)) (vecW : ∀ z ∈ wordsV x, bits z ≤ (W.env 0).width) :
    ∃ t v, Steps W (block seedHeader) m t 8 ∧
      Steps W (copyFrom 116 119 114) t v (16 * a.n + 7) ∧
      SameOutside ({119, 120, 123} ∪ Finset.Ico b (b + 4)) m t ∧
      SameOutside (Copy.writes (b + 4) (wordsV x).length) t v ∧
      v 119 = (b + 4 : ℕ) ∧
      Stored t b (journalHeader 0 1 rho) ∧
      Stored v (b + 4) (wordsV x) := by
  obtain ⟨t, head, ft, atT, jhead⟩ := seedHeader_io (W := W) (b := b) rho bLo (by omega)
    one zero four log num den numW denW
  have stable (i : ℕ) (hr : i ≠ 119 ∧ i ≠ 120 ∧ i ≠ 123) (low : i < b) : t i = m i :=
    ft i (by simp [Finset.mem_Ico, hr.1, hr.2.1, hr.2.2]; omega)
  obtain ⟨v, copy, fv, vector⟩ := copyFrom_path (W := W) (src := src) (dst := b + 4) (xs := wordsV x)
    116 119 114 (by decide) (by decide) (by decide)
    ((stable 5 (by decide) (by omega)).trans zero)
    ((stable 116 (by decide) (by omega)).trans r116) atT
    (by change t 114 = ((wordsV x).length : ℤ); rw [vectorLength]
        exact (stable 114 (by decide) (by omega)).trans r114)
    srcLo (by omega) (by rw [vectorLength]; omega) (by rw [vectorLength]; omega)
    (Or.inr (by rw [vectorLength]; omega))
    (stored_stable vecData ft (by intro i h; rw [vectorLength] at h; simp [Finset.mem_Ico]; omega)) vecW
  refine ⟨t, v, head, ?_, ft, fv,
    (fv 119 (by simp [Copy.writes, Copy.bankWrites, Finset.mem_Ico]; omega)).trans atT, jhead, vector⟩
  simpa only [vectorLength, show 8 * (2 * a.n) + 7 = 16 * a.n + 7 by omega] using copy

private theorem seedJournalCore {W : Window} {a : Input} {b src : ℕ} {m : Memory}
    (col : Fin a.n) (hit : seedVec a = (column a.B a.valid col).val)
    (srcLo : 257 < src) (srcHi : src + 2 * a.n ≤ b)
    (bLo : 257 < b) (bHi : b + 4 + 3 * a.n ≤ W.hi) (keyWord : a.n * a.n ≤ W.hi)
    (one : m 4 = 1) (zero : m 5 = 0) (four : m 142 = 4) (r112 : m 112 = a.n)
    (log : m 113 = b) (r114 : m 114 = (2 * a.n : ℕ)) (r116 : m 116 = src)
    (index : m 128 = col.val)
    (num : m 23 = (rationalInfNorm (seedVec a)).num)
    (den : m 24 = (rationalInfNorm (seedVec a)).den)
    (numW : bits (rationalInfNorm (seedVec a)).num ≤ (W.env 0).width)
    (denW : addressBits (rationalInfNorm (seedVec a)).den ≤ (W.env 0).width)
    (vecData : Stored m src (wordsV (seedVec a)))
    (vecW : ∀ z ∈ wordsV (seedVec a), bits z ≤ (W.env 0).width) :
    ∃ t v t' z k, Steps W (block seedHeader) m t 8 ∧
      Steps W (copyFrom 116 119 114) t v (16 * a.n + 7) ∧
      Steps W (block seedKeyStart) v t' 3 ∧
      Steps W (.whilePos 129 seedKeyItem) t' z k ∧ k ≤ 12 * a.n + 3 ∧
      SameOutside ({119, 120, 123} ∪ Finset.Ico b (b + 4)) m t ∧
      SameOutside (Copy.writes (b + 4) (wordsV (seedVec a)).length) t v ∧
      SameOutside (keyWrites (b + 4 + 2 * a.n) a.n) v z ∧
      Stored z b (Small.journalWords a (.seed a)) := by
  obtain ⟨t, v, head, copy, ft, fv, reg119, jhead, vector⟩ :=
    seedHeaderAndVectorCore (seedVec a) (rationalInfNorm (seedVec a)) srcLo srcHi bLo bHi
      one zero four log r114 r116 num den numW denW vecData vecW
  have both (i : ℕ) (h : i < b) (bank : i ∉ Copy.bankWrites) (h' : i ≠ 119 ∧ i ≠ 120 ∧ i ≠ 123) :
      v i = m i :=
    (fv i (by simp [Copy.writes, bank, Finset.mem_Ico]; omega)).trans
      (ft i (by simp [Finset.mem_Ico, h'.1, h'.2.1, h'.2.2]; omega))
  obtain ⟨t', z, k, keyInit, keyLoop, paid, fz, keys⟩ := seedKeys_path col (by omega : 257 < b + 4)
    (by omega : (b + 4) + a.n + a.n + a.n ≤ W.hi) keyWord
    ((both 5 (by omega) (by decide) (by decide)).trans zero)
    ((both 4 (by omega) (by decide) (by decide)).trans one)
    ((both 112 (by omega) (by decide) (by decide)).trans r112) reg119
    ((both 114 (by omega) (by decide) (by decide)).trans r114)
    ((both 128 (by omega) (by decide) (by decide)).trans index)
  have headZ : Stored z b (journalHeader 0 1 (rationalInfNorm (seedVec a))) :=
    stored_stable (stored_stable jhead fv (by
      intro i h; have il : i < 4 := h; simp [Copy.writes, Copy.bankWrites, Finset.mem_Ico]; omega))
      fz (by intro i h; have il : i < 4 := h; simp [keyWrites, Finset.mem_Ico]; omega)
  have pair : Stored z (b + 4) (recordWords a (seedVec a)) := by
    change Stored z (b + 4) (recordWords a (initial a.B a.valid).val)
    rw [seed_recordWords a col hit]
    exact stored_append (stored_stable vector fz (by intro i h; rw [vectorLength] at h; simp [keyWrites, Finset.mem_Ico]; omega))
      (by simpa [keyWords, vectorLength] using keys)
  refine ⟨t, v, t', z, k, head, copy, keyInit, keyLoop, paid, ft, fv, fz, ?_⟩
  simpa only [Small.journalWords, Journal.seed, journalHeader, seedVec, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil] using
    stored_append headZ (show Stored z (b + (journalHeader 0 1 (rationalInfNorm (seedVec a))).length)
      (recordWords a (seedVec a)) from pair)

private theorem seedJournal_bounds {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi)
    (room : w.ptr + (seedPayload p a).length + 1 ≤ w.hi) :
    let src := w.ptr + 1 + (seedBefore a).length
    257 < src ∧ src + 2 * a.n ≤ p.logBase a ∧
    257 < p.logBase a ∧ p.logBase a + 4 + 3 * a.n ≤ (p.window a).hi ∧
    a.n * a.n ≤ (p.window a).hi ∧
    payloadEnd w (seedPayload p a) - 6 - 2 * a.n = src := by
  have above := w.above
  have gl := globalHi p a hi
  obtain ⟨logLo, logCap, logHi⟩ := logBounds p a
  have rootLog : (rootWindow a).hi ≤ p.logBase a := Nat.le_add_right _ _
  have len : (seedPayload p a).length = (seedBefore a).length + 2 * a.n + 6 := by
    simp [seedPayload, seedBefore, seeded, Amplify.handle_length, vectorLength]; omega
  have base : (wordsB a.B).length ≤ (seedBefore a).length := by
    simp only [seedBefore, ctx, List.length_append, List.length_cons, List.length_nil]; omega
  rw [basisLength] at base
  exact ⟨by omega, by omega, logLo, by omega, by omega, by unfold payloadEnd; omega⟩

private theorem seedJournal_frame {p : Prices} {a : Input} {w : Window} {m t v z : Memory}
    (hi : w.hi ≤ (rootWindow a).hi)
    (pk : PacketData w (seedPayload p a) m)
    (ft : SameOutside ({119, 120, 123} ∪ Finset.Ico (p.logBase a) (p.logBase a + 4)) m t)
    (fv : SameOutside (Copy.writes (p.logBase a + 4) (wordsV (seedVec a)).length) t v)
    (fz : SameOutside (keyWrites (p.logBase a + 4 + 2 * a.n) a.n) v z) :
    SameOutside (candidateCells p a w) m z ∧ PacketData w (seedPayload p a) z := by
  have above := w.above; have room := pk.room
  obtain ⟨logLo, logCap, _⟩ := logBounds p a
  have rootLog : (rootWindow a).hi ≤ p.logBase a := Nat.le_add_right _ _
  have bankSub : Finset.range 258 ⊆ candidateCells p a w := (bankSubset w).trans Finset.subset_union_left
  have subOf {R : Finset ℕ} {lo hi' : ℕ} (hR : R ⊆ Finset.range 258)
      (hlo : p.logBase a ≤ lo) (hhi : hi' ≤ p.indexA a) :
      R ∪ Finset.Ico lo hi' ⊆ candidateCells p a w :=
    Finset.union_subset (hR.trans bankSub) ((Finset.Ico_subset_Ico hlo hhi).trans Finset.subset_union_right)
  have keepPk {x y : Memory} {R : Finset ℕ} {lo hi' : ℕ} (h : PacketData w (seedPayload p a) x)
      (f : SameOutside (R ∪ Finset.Ico lo hi') x y) (hR : ∀ i ∈ R, 3 ≤ i ∧ i < 257) (hlo : w.hi ≤ lo) :
      PacketData w (seedPayload p a) y := packet_stable h f fun i hi => by
    rw [Finset.mem_union, Finset.mem_Ico]; push Not
    exact ⟨fun hr => by have := hR i hr; omega, fun _ => by omega⟩
  have fv' : SameOutside (Copy.bankWrites ∪ Finset.Ico (p.logBase a + 4) (p.logBase a + 4 + 2 * a.n)) t v := by
    simpa only [Copy.writes, vectorLength] using fv
  exact ⟨(ft.mono (subOf (by decide) le_rfl (by omega))).trans
      ((fv'.mono (subOf (by decide) (by omega) (by omega))).trans
        (fz.mono (subOf (by decide) (by omega) (by omega)))),
    keepPk (keepPk (keepPk pk ft (by decide) (by omega)) fv' (by decide) (by omega))
      fz (by decide) (by omega)⟩

theorem seedJournalSteps : SeedJournalSteps := by
  intro p a w m hi pk r col hit index num den
  have wd : WordBound a (wordsV (seedVec a)) := fun _ hz => seeded_bits a (List.mem_append_right _ hz)
  have nwd := normWordBound a (seedVec a) wd
  have width := payload_width p a
  obtain ⟨srcLo, srcHi, logLo, bHi, keyWord, eSrc⟩ := seedJournal_bounds (p := p) hi pk.room
  obtain ⟨t, v, t', z, k, head, copy, keyInit, keyLoop, paid, ft, fv, fz, logZ⟩ :=
    seedJournalCore (W := p.window a) (b := p.logBase a) (src := w.ptr + 1 + (seedBefore a).length)
      col hit srcLo srcHi logLo bHi keyWord
      r.one r.zero r.headLen r.handleDim r.log r.vecLen (r.vectorAt.trans (congrArg Int.ofNat eSrc))
      index num den
      ((nwd (rationalInfNorm (seedVec a)).num (by simp [wordsQ])).trans (by omega))
      ((nwd ((rationalInfNorm (seedVec a)).den : ℤ) (by simp [wordsQ])).trans (by omega))
      (seedReadback pk).2.1 (fun q hq => (wd q hq).trans (by omega))
  obtain ⟨frame, zp⟩ := seedJournal_frame hi pk ft fv fz
  exact ⟨t, v, t', z, k, head, copy, keyInit, keyLoop, paid, frame, zp, logZ⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
