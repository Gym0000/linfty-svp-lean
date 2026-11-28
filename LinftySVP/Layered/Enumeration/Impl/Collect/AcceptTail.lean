import LinftySVP.Layered.Enumeration.Impl.Collect.AcceptBlocks

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf
open Main.Impl.Leaf.Copy (Stored)
open Implementation (rationalInfNorm)
open scoped Classical

set_option linter.unusedSimpArgs false

def appendRegs : Finset ℕ := {16, 17, 18, 19, 20, 119, 123, 124, 138, 149, 256}

def acceptCandRegs : Finset ℕ :=
  Finset.Ico 16 30 ∪ {119, 120, 121, 122, 123, 124, 125, 137, 138, 149, 256}

private theorem not_mem_acceptCand_of_between {p : Prices} {a : Input} {i : ℕ}
    (lo : 257 < i) (hi : i < p.logBase a) : i ∉ acceptCandRegs ∪ p.logCells a := by
  rw [Finset.mem_union, Prices.logCells, Finset.mem_Ico]; push Not
  exact ⟨not_mem_of_sub_range (n := 258) (by decide) (by omega), fun _ => by omega⟩

private theorem rows_flatMap_length (a : Input) (rows : List (Vec a.n)) :
    (rows.flatMap (recordWords a)).length = rows.length * (3 * a.n) := by
  induction rows with
  | nil => simp
  | cons v vs ih =>
    have sr : (recordWords a v).length = 3 * a.n := by simp [recordWords, vectorLength]; omega
    simp [sr, ih]; ring

private theorem stored_journal_after_append {a : Input} {b : ℕ} {j : Journal a.n} {x : Vec a.n}
    {u : Memory} (accepted : x ∈ lattice a.B ∧ x ≠ 0) (leRho : rationalInfNorm x ≤ j.rho)
    (h0 : u b = if rationalInfNorm x < j.rho then (j.rows.length : ℤ) else (j.first : ℤ))
    (h1 : u (b + 1) = ((j.rows.length + 1 : ℕ) : ℤ))
    (h2 : u (b + 2) = if rationalInfNorm x < j.rho then (rationalInfNorm x).num else j.rho.num)
    (h3 : u (b + 3) = if rationalInfNorm x < j.rho then (rationalInfNorm x).den else j.rho.den)
    (oldRows : Stored u (b + 4) (j.rows.flatMap (recordWords a)))
    (newRec : Stored u (b + 4 + j.rows.length * (3 * a.n)) (recordWords a x)) :
    Stored u b (Small.journalWords a (j.push a.B x)) := by
  have allRows : Stored u (b + 4) ((j.rows ++ [x]).flatMap (recordWords a)) := by
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact stored_append oldRows (rows_flatMap_length a j.rows ▸ newRec)
  have mk (f : ℕ) (r : ℚ) (hf : u b = f) (hn : u (b + 2) = r.num) (hd : u (b + 3) = r.den) :
      Stored u b (Small.journalWords a ⟨j.rows ++ [x], f, r⟩) := by
    unfold Small.journalWords; dsimp only
    rw [show (j.rows ++ [x]).length = j.rows.length + 1 by simp]
    refine stored_append (fun i hi => by
      have il : i < 4 := by simpa [wordsQ] using hi
      interval_cases i <;> simpa [wordsQ] using (by assumption)) ?_
    simpa [wordsQ] using allRows
  rw [push_accepted a j x accepted]
  by_cases improves : rationalInfNorm x < j.rho
  · simp only [ite_eq_left improves] at h0 h2 h3 ⊢
    exact mk j.rows.length (rationalInfNorm x) h0 h2 h3
  · have eqRho : rationalInfNorm x = j.rho := le_antisymm leRho (le_of_not_gt improves)
    simp only [ite_eq_right improves, ite_eq_left eqRho] at h0 h2 h3 ⊢
    exact mk j.first j.rho h0 h2 h3

private theorem appendRecord_core {W : Window} {a : Input} {b atX atCoords : ℕ}
    {j : Journal a.n} {x : Vec a.n} {m : Memory}
    (accepted : x ∈ lattice a.B ∧ x ≠ 0)
    (leRho : rationalInfNorm x ≤ j.rho)
    (bLo : 257 < b) (bHi : b + 4 + (j.rows.length + 1) * (3 * a.n) ≤ W.hi)
    (usedHi : j.rows.length + 1 ≤ W.hi)
    (xLo : 257 < atX) (xHi : atX + 2 * a.n ≤ b)
    (cLo : 257 < atCoords) (cHi : atCoords + a.n ≤ b)
    (one : m 4 = 1) (zero : m 5 = 0) (two : m 6 = 2)
    (r112 : m 112 = a.n) (r113 : m 113 = b) (r114 : m 114 = (2 * a.n : ℕ))
    (r116 : m 116 = atX) (r118 : m 118 = atCoords)
    (r120 : m 120 = j.rows.length)
    (r121 : m 121 = (rationalInfNorm x).num) (r122 : m 122 = (rationalInfNorm x).den)
    (r137 : m 137 = (rationalInfNorm x).num * j.rho.den - j.rho.num * (rationalInfNorm x).den)
    (r142 : m 142 = 4)
    (wdiff : bits (m 137) ≤ (W.env 0).width)
    (xNumW : bits (rationalInfNorm x).num ≤ (W.env 0).width)
    (xDenW : bits ((rationalInfNorm x).den : ℤ) ≤ (W.env 0).width)
    (xW : ∀ z ∈ wordsV x, bits z ≤ (W.env 0).width)
    (coordW : ∀ i, bits (coord a.B x i) ≤ (W.env 0).width)
    (xData : Stored m atX (wordsV x))
    (cData : Stored m atCoords (List.ofFn (coord a.B x)))
    (logData : Stored m b (Small.journalWords a j)) :
    Path W (appendRegs ∪ Finset.Ico b (b + 4 + (j.rows.length + 1) * (3 * a.n)))
      appendRecord m (24 * a.n + 31)
      (fun u => Stored u b (Small.journalWords a (j.push a.B x))) := by
  let logSeg := Finset.Ico b (b + 4 + (j.rows.length + 1) * (3 * a.n))
  have rowSplit : (j.rows.length + 1) * (3 * a.n) = j.rows.length * (3 * a.n) + 3 * a.n := by ring
  obtain ⟨t1, k1, step1, hk1, f1, t1_119⟩ :=
    rowAddress_path (W := W) (b := b) (used := j.rows.length) (n := a.n)
      bLo bHi (by omega) r112 r113 r114 r120 r142
  have keep1 (i : ℕ) (h : i ≠ 119) : t1 i = m i := f1 i (by simpa using h)
  obtain ⟨t2, step2, f2, vecWritten⟩ := copyFrom_path (W := W) (src := atX)
    (dst := b + 4 + j.rows.length * (3 * a.n)) (xs := wordsV x)
    116 119 114 (by decide) (by decide) (by decide)
    ((keep1 5 (by decide)).trans zero) ((keep1 116 (by decide)).trans r116) t1_119
    (by change t1 114 = ((wordsV x).length : ℤ); rw [vectorLength]; exact (keep1 114 (by decide)).trans r114)
    xLo (by omega) (by rw [vectorLength]; omega) (by rw [vectorLength]; omega)
    (Or.inr (by rw [vectorLength]; omega)) (stored_stable xData f1 (by intro i _; simp; omega)) xW
  have keep2 (i : ℕ) (h1 : i ∉ Copy.bankWrites) (h2 : i < b + 4 + j.rows.length * (3 * a.n)) :
      t2 i = t1 i := f2 i (by rw [Copy.writes, vectorLength, Finset.mem_union, Finset.mem_Ico]; push Not; exact ⟨h1, fun _ => by omega⟩)
  have t2_119 : t2 119 = (b + 4 + j.rows.length * (3 * a.n) : ℕ) := (keep2 119 (by decide) (by omega)).trans t1_119
  have t2_114 : t2 114 = (2 * a.n : ℕ) := (keep2 114 (by decide) (by omega)).trans ((keep1 114 (by decide)).trans r114)
  have s3 : safeBlock W [.add 149 119 114] t2 := by
    generalize hrow : b + 4 + j.rows.length * (3 * a.n) = row at t2_119
    collect_eval [t2_119, t2_114]
  let t3 := evalBlock [.add 149 119 114] t2
  have f3 : SameOutside ({149} : Finset ℕ) t2 t3 := evalBlock_frame (by collect_eval [])
  have t3_149 : t3 149 = (b + 4 + j.rows.length * (3 * a.n) + 2 * a.n : ℕ) := by collect_eval [t3, t2_119, t2_114]
  have keep3 (i : ℕ) (h1 : i ∉ Copy.bankWrites) (h2 : i ≠ 119 ∧ i ≠ 149)
      (h3 : i < b + 4 + j.rows.length * (3 * a.n)) : t3 i = m i :=
    (f3 i (by simp [h2.2])).trans ((keep2 i h1 h3).trans (keep1 i h2.1))
  have t3_cData : Stored t3 atCoords (List.ofFn (coord a.B x)) := fun i hi => by
    have il : i < a.n := by simpa using hi
    exact (keep3 (atCoords + i) (not_mem_of_sub_range (n := 258) (by decide) (by omega)) (by omega) (by omega)).trans (cData i hi)
  obtain ⟨t4, step4, f4, coordWritten⟩ := copyFrom_path (W := W) (src := atCoords)
    (dst := b + 4 + j.rows.length * (3 * a.n) + 2 * a.n)
    (xs := List.ofFn (coord a.B x)) 118 149 112 (by decide) (by decide) (by decide)
    ((keep3 5 (by decide) (by decide) (by omega)).trans zero)
    ((keep3 118 (by decide) (by decide) (by omega)).trans r118) t3_149
    (by change t3 112 = ((List.ofFn (coord a.B x)).length : ℤ); rw [List.length_ofFn]
        exact (keep3 112 (by decide) (by decide) (by omega)).trans r112)
    cLo (by omega) (by rw [List.length_ofFn]; omega) (by rw [List.length_ofFn]; omega)
    (Or.inr (by rw [List.length_ofFn]; omega)) t3_cData
    (fun z hz => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz; exact coordW i)
  have keep4 (i : ℕ) (h1 : i ∉ Copy.bankWrites) (h2 : i ≠ 119 ∧ i ≠ 149)
      (h3 : i < b + 4 + j.rows.length * (3 * a.n)) : t4 i = m i :=
    (f4 i (by rw [Copy.writes, List.length_ofFn, Finset.mem_union, Finset.mem_Ico]; push Not; exact ⟨h1, fun _ => by omega⟩)).trans (keep3 i h1 h2 h3)
  obtain ⟨t5, k5, step5, hk5, f5, t5_b1, t5_138, w138⟩ :=
    finishAppend_path (W := W) (b := b) (used := j.rows.length)
      (diff := (rationalInfNorm x).num * j.rho.den - j.rho.num * (rationalInfNorm x).den)
      bLo (by omega) usedHi
      ((keep4 4 (by decide) (by decide) (by omega)).trans one)
      ((keep4 5 (by decide) (by decide) (by omega)).trans zero)
      ((keep4 113 (by decide) (by decide) (by omega)).trans r113)
      ((keep4 120 (by decide) (by decide) (by omega)).trans r120)
      ((keep4 137 (by decide) (by decide) (by omega)).trans r137) (r137 ▸ wdiff)
  have keep5 (i : ℕ) (h1 : i ∉ Copy.bankWrites)
      (h2 : i ≠ 119 ∧ i ≠ 123 ∧ i ≠ 124 ∧ i ≠ 138 ∧ i ≠ 149 ∧ i ≠ b + 1)
      (h3 : i < b + 4 + j.rows.length * (3 * a.n)) : t5 i = m i :=
    (f5 i (by simp [h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.2])).trans (keep4 i h1 ⟨h2.1, h2.2.2.2.2.1⟩ h3)
  have recAtT5 : Stored t5 (b + 4 + j.rows.length * (3 * a.n)) (recordWords a x) :=
    stored_stable (stored_append (stored_stable (stored_stable vecWritten f3 (by intro i _; simp; omega)) f4 (by
      intro i hi; rw [vectorLength] at hi
      rw [Copy.writes, List.length_ofFn, Finset.mem_union, Finset.mem_Ico]; push Not
      exact ⟨not_mem_of_sub_range (n := 258) (by decide) (by omega), fun _ => by omega⟩)) (by rw [vectorLength]; exact coordWritten))
      f5 (by intro i _; simp; omega)
  have oldHeader : Stored m b ([(j.first : ℤ), (j.rows.length : ℤ)] ++ wordsQ j.rho) :=
    stored_left (ys := j.rows.flatMap (recordWords a)) logData
  have oldRowsM : Stored m (b + 4) (j.rows.flatMap (recordWords a)) := by
    have h := stored_right (xs := [(j.first : ℤ), (j.rows.length : ℤ)] ++ wordsQ j.rho) logData
    simpa [wordsQ] using h
  have oldRowsT5 : Stored t5 (b + 4) (j.rows.flatMap (recordWords a)) := fun i hi => by
    have il : i < j.rows.length * (3 * a.n) := rows_flatMap_length a j.rows ▸ hi
    exact (keep5 (b + 4 + i) (not_mem_of_sub_range (n := 258) (by decide) (by omega)) (by omega) (by omega)).trans (oldRowsM i hi)
  have ctrl : ctl < W.hi := by rw [control_eq]; omega
  have signNeg : 0 < -((rationalInfNorm x).num * j.rho.den - j.rho.num * (rationalInfNorm x).den) ↔
      rationalInfNorm x < j.rho := by rw [neg_pos]; exact ratio_cross_lt (rationalInfNorm x) j.rho
  have subLog {R : Finset ℕ} {lo hi : ℕ} (hR : R ⊆ appendRegs) (hlo : b ≤ lo)
      (hhi : hi ≤ b + 4 + (j.rows.length + 1) * (3 * a.n)) : R ∪ Finset.Ico lo hi ⊆ appendRegs ∪ logSeg :=
    Finset.union_subset (hR.trans Finset.subset_union_left) ((Finset.Ico_subset_Ico hlo hhi).trans Finset.subset_union_right)
  have sub6 : ({123, b, b + 2, b + 3} : Finset ℕ) ⊆ appendRegs ∪ logSeg := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (by decide)
    all_goals exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  obtain ⟨u, k6, step6, hk6, f6, h0, h1, h2, h3, rowsU, recU⟩ :
      ∃ u k6, Steps W (.ifPos 138 (block startEpoch) .skip) t5 u k6 ∧ k6 ≤ 8 ∧
        SameOutside (appendRegs ∪ logSeg) t5 u ∧
        u b = (if rationalInfNorm x < j.rho then (j.rows.length : ℤ) else (j.first : ℤ)) ∧
        u (b + 1) = ((j.rows.length + 1 : ℕ) : ℤ) ∧
        u (b + 2) = (if rationalInfNorm x < j.rho then (rationalInfNorm x).num else j.rho.num) ∧
        u (b + 3) = (if rationalInfNorm x < j.rho then (rationalInfNorm x).den else j.rho.den) ∧
        Stored u (b + 4) (j.rows.flatMap (recordWords a)) ∧
        Stored u (b + 4 + j.rows.length * (3 * a.n)) (recordWords a x) := by
    by_cases improves : rationalInfNorm x < j.rho
    · obtain ⟨u, k, st, hk, fu, ub, ub2, ub3⟩ :=
        startEpoch_path (W := W) (b := b) (used := j.rows.length)
          (num := (rationalInfNorm x).num) (den := (rationalInfNorm x).den)
          bLo (by omega) (by omega)
          ((keep5 4 (by decide) (by omega) (by omega)).trans one)
          ((keep5 6 (by decide) (by omega) (by omega)).trans two)
          ((keep5 113 (by decide) (by omega) (by omega)).trans r113)
          ((keep5 120 (by decide) (by omega) (by omega)).trans r120)
          ((keep5 121 (by decide) (by omega) (by omega)).trans r121)
          ((keep5 122 (by decide) (by omega) (by omega)).trans r122) xNumW xDenW
      exact ⟨u, 1 + k, Steps.ifTrue (r := 138) (by change 0 < t5 138; rw [t5_138]; exact signNeg.mpr improves)
        ctrl w138 st, by omega, fu.mono sub6, by simp [improves, ub],
        (fu (b + 1) (by simp; omega)).trans t5_b1, by simp [improves, ub2], by simp [improves, ub3],
        stored_stable oldRowsT5 fu (by intro i _; simp; omega),
        stored_stable recAtT5 fu (by intro i _; simp; omega)⟩
    · have keepCtl (k : ℕ) (hk : k ≠ 1) (hk4 : k < 4) :
          (t5.update ctl 1) (b + k) = m (b + k) := by
        simp only [Finsupp.update_apply, show b + k ≠ ctl by rw [control_eq]; omega, ite_false]
        exact keep5 (b + k) (not_mem_of_sub_range (n := 258) (by decide) (by omega)) (by omega) (by omega)
      refine ⟨t5.update ctl 1, 3,
        Steps.ifFalse (r := 138) (by change ¬0 < t5 138; rw [t5_138]; exact mt signNeg.mp improves)
          ctrl w138 (Steps.skip W t5), by decide,
        (SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide)) _,
        by simp only [ite_eq_right improves]; simpa [wordsQ] using (keepCtl 0 (by decide) (by decide)).trans (oldHeader 0 (by simp [wordsQ])),
        by simpa [Finsupp.update_apply, show b + 1 ≠ ctl by rw [control_eq]; omega] using t5_b1,
        by simp only [ite_eq_right improves]; simpa [wordsQ] using (keepCtl 2 (by decide) (by decide)).trans (oldHeader 2 (by simp [wordsQ])),
        by simp only [ite_eq_right improves]; simpa [wordsQ] using (keepCtl 3 (by decide) (by decide)).trans (oldHeader 3 (by simp [wordsQ])),
        stored_stable oldRowsT5 (SameOutside.update_singleton _ _ _) (by intro i _; simp [control_eq]; omega),
        stored_stable recAtT5 (SameOutside.update_singleton _ _ _) (by intro i _; simp [control_eq]; omega)⟩
  have sub2 : Copy.writes (b + 4 + j.rows.length * (3 * a.n)) (wordsV x).length ⊆ appendRegs ∪ logSeg := by
    rw [Copy.writes, vectorLength]; exact subLog (by decide) (by omega) (by omega)
  have sub4 : Copy.writes (b + 4 + j.rows.length * (3 * a.n) + 2 * a.n)
      (List.ofFn (coord a.B x)).length ⊆ appendRegs ∪ logSeg := by
    rw [Copy.writes, List.length_ofFn]; exact subLog (by decide) (by omega) (by omega)
  have sub5 : ({123, 124, 138, b + 1} : Finset ℕ) ⊆ appendRegs ∪ logSeg := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  exact ⟨u, k1 + ((8 * (wordsV x).length + 7) + (1 + ((8 * (List.ofFn (coord a.B x)).length + 7) + (k5 + k6)))),
    step1.seq (step2.seq ((Steps.block _ s3).seq (step4.seq (step5.seq step6)))),
    by rw [vectorLength, List.length_ofFn]; omega,
    (f1.mono (Finset.Subset.trans (by decide) Finset.subset_union_left)).trans
      ((f2.mono sub2).trans ((f3.mono (Finset.Subset.trans (by decide) Finset.subset_union_left)).trans
        ((f4.mono sub4).trans ((f5.mono sub5).trans f6)))),
    stored_journal_after_append accepted leRho h0 h1 h2 h3 rowsU recU⟩

private theorem appendRecord_path {p : Prices} {a : Input} {atX atCoords : ℕ}
    {j : Journal a.n} {x : Vec a.n} {m : Memory}
    (accepted : x ∈ lattice a.B ∧ x ≠ 0)
    (leRho : rationalInfNorm x ≤ j.rho)
    (xLo : 257 < atX) (xHi : atX + 2 * a.n ≤ p.logBase a)
    (cLo : 257 < atCoords) (cHi : atCoords + a.n ≤ p.logBase a)
    (room : j.rows.length < p.slots a)
    (one : m 4 = 1) (zero : m 5 = 0) (two : m 6 = 2)
    (r112 : m 112 = a.n) (r113 : m 113 = p.logBase a) (r114 : m 114 = (2 * a.n : ℕ))
    (r116 : m 116 = atX) (r118 : m 118 = atCoords)
    (r120 : m 120 = j.rows.length)
    (r121 : m 121 = (rationalInfNorm x).num) (r122 : m 122 = (rationalInfNorm x).den)
    (r137 : m 137 = (rationalInfNorm x).num * j.rho.den - j.rho.num * (rationalInfNorm x).den)
    (r142 : m 142 = 4)
    (wdiff : bits (m 137) ≤ ((p.window a).env 0).width)
    (xW : WordBound a (wordsV x))
    (coordW : ∀ i, bits (coord a.B x i) ≤ ((p.window a).env 0).width)
    (xData : Stored m atX (wordsV x))
    (cData : Stored m atCoords (List.ofFn (coord a.B x)))
    (logData : Stored m (p.logBase a) (Small.journalWords a j)) :
    Path (p.window a) (appendRegs ∪ p.logCells a) appendRecord m (24 * a.n + 31)
      (fun u => Stored u (p.logBase a) (Small.journalWords a (j.push a.B x))) := by
  obtain ⟨bLo, _, logHi⟩ := logBounds p a
  have endRow : p.logBase a + 4 + (j.rows.length + 1) * (3 * a.n) ≤ p.indexA a := by
    have := Nat.mul_le_mul_right (3 * a.n) (show j.rows.length + 1 ≤ p.slots a by omega)
    unfold Prices.indexA; omega
  have width := payload_width p a; have nwd := normWordBound a x xW
  obtain ⟨u, k, run, hk, fu, out⟩ := appendRecord_core (W := p.window a) (b := p.logBase a)
    accepted leRho bLo (by omega) (le_trans room (p.handle_addresses_lt a).2.2.2.2.le)
    xLo xHi cLo cHi one zero two r112 r113 r114 r116 r118 r120 r121 r122 r137 r142 wdiff
    ((nwd (rationalInfNorm x).num (by simp [wordsQ])).trans (by omega))
    ((nwd ((rationalInfNorm x).den : ℤ) (by simp [wordsQ])).trans (by omega))
    (fun z hz => (xW z hz).trans (by omega)) coordW xData cData logData
  exact ⟨u, k, run, hk, fu.mono (Finset.union_subset_union_right (Finset.Ico_subset_Ico le_rfl endRow)), out⟩

private theorem acceptCandidate_path {p : Prices} {base : Main.Obligations}
    (R : ResourceBounds p base)
    {a : Input} {w : Window} {j : Journal a.n} {bCand : Candidate a.B} {x : Vec a.n} {m : Memory}
    {atBest atX atCoords : ℕ}
    (accepted : x ∈ lattice a.B ∧ x ≠ 0)
    (hi : w.hi ≤ (rootWindow a).hi)
    (room : j.rows.length < p.slots a)
    (bW : WordBound a (wordsV bCand.val))
    (xW : WordBound a (wordsV x))
    (bestLo : 257 < atBest) (bestHi : atBest + 2 * a.n ≤ w.hi)
    (xLo : 257 < atX) (xHi : atX + 2 * a.n ≤ w.hi)
    (cLo : 257 < atCoords) (cHi : atCoords + a.n ≤ w.hi)
    (one : m 4 = 1) (zero : m 5 = 0) (two : m 6 = 2) (r7 : m 7 = a.n)
    (r112 : m 112 = a.n) (r113 : m 113 = p.logBase a) (r114 : m 114 = (2 * a.n : ℕ))
    (r116 : m 116 = atX) (r117 : m 117 = atBest) (r118 : m 118 = atCoords)
    (r125 : m 125 = atBest) (r142 : m 142 = 4)
    (bData : Stored m atBest (wordsV bCand.val))
    (xData : Stored m atX (wordsV x))
    (cData : Stored m atCoords (List.ofFn (coord a.B x)))
    (jrep : holds (journalRep p a j) m) :
    Path (p.window a) (acceptCandRegs ∪ p.logCells a) acceptCandidate m (56 * a.n + 76)
      (fun u => u 125 = ((if rationalInfNorm x < rationalInfNorm bCand.val then atX else atBest : ℕ) : ℤ) ∧
        Stored u (p.logBase a) (Small.journalWords a (j.push a.B x))) := by
  have gl := globalHi p a hi; obtain ⟨logLo, _, logHi⟩ := logBounds p a
  have rootLog : (rootWindow a).hi ≤ p.logBase a := Nat.le_add_right _ _
  have width := payload_width p a
  have xNormW := normWordBound a x xW; have bNormW := normWordBound a bCand.val bW
  obtain ⟨dRep, hRep⟩ := jrep; have rhoW := journalRadiusBound hRep
  have logData : Stored m (p.logBase a) (Small.journalWords a j) := Small.journal_stored ⟨dRep, hRep⟩
  obtain ⟨t1, k1, step1, hk1, f1, t1_23, t1_24⟩ := normFrom_path (p := p) (b := atX) 116 (by decide) x
    xLo (by omega) r116 r7 one zero two xData xW
  obtain ⟨t2, k2, step2, hk2, f2, t2_120, t2_121, t2_122, t2_137, w137⟩ :=
    readRadius_path (W := p.window a) (b := p.logBase a) (used := j.rows.length) (E := payloadBits a)
      (rationalInfNorm x) j.rho logLo (by omega) (le_trans room.le (p.handle_addresses_lt a).2.2.2.2.le)
      ((f1 4 (by decide)).trans one) ((f1 5 (by decide)).trans zero) ((f1 6 (by decide)).trans two)
      ((f1 113 (by decide)).trans r113) t1_23 t1_24
      ((f1 _ (not_mem_of_sub_range (n := 258) (by decide) (by omega))).trans (by simpa [Small.journalWords, wordsQ] using logData 1 (by simp [Small.journalWords, wordsQ])))
      ((f1 _ (not_mem_of_sub_range (n := 258) (by decide) (by omega))).trans (by simpa [Small.journalWords, wordsQ] using logData 2 (by simp [Small.journalWords, wordsQ])))
      ((f1 _ (not_mem_of_sub_range (n := 258) (by decide) (by omega))).trans (by simpa [Small.journalWords, wordsQ] using logData 3 (by simp [Small.journalWords, wordsQ])))
      (xNormW _ (by simp [wordsQ])) (xNormW _ (by simp [wordsQ]))
      (rhoW _ (by simp [wordsQ])) (rhoW _ (by simp [wordsQ])) (by omega)
  have keep12 (i : ℕ) (h1 : i ∉ normWrites) (h2 : i ∉ readRadiusWrites) : t2 i = m i := (f2 i h2).trans (f1 i h1)
  have f12 : SameOutside (acceptCandRegs ∪ p.logCells a) m t2 :=
    (f1.mono (Finset.Subset.trans (by decide) Finset.subset_union_left)).trans
      (f2.mono (Finset.Subset.trans (by decide) Finset.subset_union_left))
  have t2_logData : Stored t2 (p.logBase a) (Small.journalWords a j) := fun i hi =>
    (keep12 _ (not_mem_of_sub_range (n := 258) (by decide) (by omega)) (not_mem_of_sub_range (n := 258) (by decide) (by omega))).trans (logData i hi)
  have ctrl : ctl < (p.window a).hi := by rw [control_eq]; omega
  have signGt : 0 < t2 137 ↔ j.rho < rationalInfNorm x := by rw [t2_137]; exact ratio_cross_gt _ _
  obtain ⟨t3, k3, step3, hk3, f3, logT3⟩ :
      ∃ t3 k3, Steps (p.window a) (.ifPos 137 .skip appendRecord) t2 t3 k3 ∧ k3 ≤ 24 * a.n + 34 ∧
        SameOutside (appendRegs ∪ p.logCells a) t2 t3 ∧
        Stored t3 (p.logBase a) (Small.journalWords a (j.push a.B x)) := by
    by_cases gt : j.rho < rationalInfNorm x
    · have pushEq : j.push a.B x = j := by rw [push_accepted a j x accepted]; simp [not_lt_of_gt gt, ne_of_gt gt]
      exact ⟨t2, 1, Steps.ifTrue (r := 137) (by change 0 < t2 137; exact signGt.mpr gt) ctrl w137
        (Steps.skip (p.window a) t2), by omega, SameOutside.refl _ _, pushEq.symm ▸ t2_logData⟩
    · obtain ⟨z, kz, app, hkz, fz, zLog⟩ := appendRecord_path (p := p) (a := a)
        (atX := atX) (atCoords := atCoords) accepted (le_of_not_gt gt) xLo (by omega) cLo (by omega) room
        ((keep12 4 (by decide) (by decide)).trans one) ((keep12 5 (by decide) (by decide)).trans zero)
        ((keep12 6 (by decide) (by decide)).trans two) ((keep12 112 (by decide) (by decide)).trans r112)
        ((keep12 113 (by decide) (by decide)).trans r113) ((keep12 114 (by decide) (by decide)).trans r114)
        ((keep12 116 (by decide) (by decide)).trans r116) ((keep12 118 (by decide) (by decide)).trans r118)
        t2_120 t2_121 t2_122 t2_137 ((keep12 142 (by decide) (by decide)).trans r142)
        w137 xW (fun i => (R.coord_bits a x accepted.1 xW i).trans (coordinateWidth p a))
        (stored_stable xData f12 (by intro i hi; rw [vectorLength] at hi; exact not_mem_acceptCand_of_between (by omega) (by omega)))
        (stored_stable cData f12 (by intro i hi; rw [List.length_ofFn] at hi; exact not_mem_acceptCand_of_between (by omega) (by omega)))
        t2_logData
      exact ⟨z.update ctl 1, 1 + kz + 2,
        Steps.ifFalse (r := 137) (by change ¬0 < t2 137; exact mt signGt.mp gt) ctrl w137 app, by omega,
        fz.update (Finset.mem_union_left _ (by decide)) _,
        stored_stable zLog (SameOutside.update_singleton _ _ _) (by intro i _; simp [control_eq]; omega)⟩
  have f13 : SameOutside (acceptCandRegs ∪ p.logCells a) m t3 :=
    f12.trans (f3.mono (Finset.union_subset_union_left (by decide)))
  have keepT3 (i : ℕ) (h : i ∉ acceptCandRegs) (lo : i < p.logBase a) : t3 i = m i :=
    f13 i (by rw [Finset.mem_union, Prices.logCells, Finset.mem_Ico]; push Not; exact ⟨h, fun _ => by omega⟩)
  have keepF3 (i : ℕ) (h : i ∉ appendRegs) (lo : i < p.logBase a) : t3 i = t2 i :=
    f3 i (by rw [Finset.mem_union, Prices.logCells, Finset.mem_Ico]; push Not; exact ⟨h, fun _ => by omega⟩)
  obtain ⟨t4, k4, step4, hk4, f4, t4_23, t4_24⟩ := normFrom_path (p := p) (b := atBest) 117 (by decide)
    bCand.val bestLo (by omega)
    ((keepT3 117 (by decide) (by omega)).trans r117) ((keepT3 7 (by decide) (by omega)).trans r7)
    ((keepT3 4 (by decide) (by omega)).trans one) ((keepT3 5 (by decide) (by omega)).trans zero)
    ((keepT3 6 (by decide) (by omega)).trans two)
    (stored_stable bData f13 (by intro i hi; rw [vectorLength] at hi; exact not_mem_acceptCand_of_between (by omega) (by omega))) bW
  obtain ⟨t5, k5, step5, hk5, f5, t5_137, w5_137⟩ :=
    compareIncumbent_path (W := p.window a) (E := payloadBits a) (rationalInfNorm bCand.val) (rationalInfNorm x)
      t4_23 t4_24 ((f4 121 (by decide)).trans ((keepF3 121 (by decide) (by omega)).trans t2_121))
      ((f4 122 (by decide)).trans ((keepF3 122 (by decide) (by omega)).trans t2_122))
      (bNormW _ (by simp [wordsQ])) (bNormW _ (by simp [wordsQ]))
      (xNormW _ (by simp [wordsQ])) (xNormW _ (by simp [wordsQ])) (by omega) (by omega)
  obtain ⟨u, k6, step6, hk6, f6, u125⟩ := chooseBest_path (W := p.window a) (atX := atX) (atBest := atBest)
    (diff := (rationalInfNorm bCand.val).num * (rationalInfNorm x).den -
      (rationalInfNorm x).num * (rationalInfNorm bCand.val).den) (by omega) (by omega)
    ((f5 5 (by decide)).trans ((f4 5 (by decide)).trans ((keepT3 5 (by decide) (by omega)).trans zero)))
    ((f5 116 (by decide)).trans ((f4 116 (by decide)).trans ((keepT3 116 (by decide) (by omega)).trans r116)))
    ((f5 125 (by decide)).trans ((f4 125 (by decide)).trans ((keepF3 125 (by decide) (by omega)).trans ((keep12 125 (by decide) (by decide)).trans r125))))
    t5_137 (t5_137 ▸ w5_137)
  have f46 : SameOutside (normWrites ∪ {137, 138} ∪ {125, 256}) t3 u :=
    (f4.mono (by decide)).trans ((f5.mono (by decide)).trans (f6.mono (by decide)))
  exact ⟨u, k1 + (k2 + (k3 + (k4 + (k5 + k6)))),
    step1.seq (step2.seq (step3.seq (step4.seq (step5.seq step6)))), by omega,
    f13.trans (f46.mono (Finset.Subset.trans (by decide) Finset.subset_union_left)),
    by simpa only [ratio_cross_gt] using u125,
    stored_stable logT3 f46 (fun i _ => not_mem_of_sub_range (n := 258) (by decide) (by omega))⟩

theorem acceptTailSteps : AcceptTailSteps := by
  intro s R a w j b x m p parent atBest ok fit jrep cres regs r117 r125
  have wp := w.above; have hWHi : w.hi ≤ (rootWindow a).hi := ok.1; have gl := globalHi p a ok.1
  have room : w.ptr + parent.length + 1 ≤ w.hi := cres.parent.room
  have plen : parent.length = 8 + 2 * (a.n * a.n) + 4 * a.n := updatePayload_length p a b x
  have bLen := basisLength a.B; have cfit := (coordinate_child_fits a x fit).1
  have clen := coordinatePayload_length a x
  have cHi : payloadEnd w parent + 3 + a.n ≤ w.hi := by
    change (payloadEnd w parent + 1) + (coordinatePayload a x).length + 1 + 2 * page a.n a.S ≤ w.hi at cfit; omega
  have hAtX : payloadEnd w parent - 6 - 2 * a.n = atBest + 2 * a.n := by unfold payloadEnd; dsimp [atBest]; omega
  have bW : WordBound a (wordsV b.val) := incumbent_bits a b ok.2.2.2.1
  have xW : WordBound a (wordsV x) := ok.2.2.2.2
  have read := update_readback cres.parent
  obtain ⟨logLo, _, _⟩ := logBounds p a
  have rootLog : (rootWindow a).hi ≤ p.logBase a := Nat.le_add_right _ _
  have ctrl : ctl < (p.window a).hi := by rw [control_eq]; omega
  let cond := x ∈ lattice a.B ∧ x ≠ 0 ∧ rationalInfNorm x < rationalInfNorm b.val
  let chosenVec : Vec a.n := if cond then x else b.val
  let chosenAddr : ℕ := if cond then atBest + 2 * a.n else atBest
  obtain ⟨u, k1, step1, hk1, f1, u125, logU⟩ :
      ∃ u k1, Steps (p.window a) (.ifPos 3 acceptCandidate .skip) m u k1 ∧ k1 ≤ 56 * a.n + 80 ∧
        SameOutside (acceptCandRegs ∪ p.logCells a) m u ∧ u 125 = chosenAddr ∧
        Stored u (p.logBase a) (Small.journalWords a (j.push a.B x)) := by
    by_cases accepted : x ∈ lattice a.B ∧ x ≠ 0
    · have flag1 : m 3 = 1 := by simp [cres.flag, accepted]
      obtain ⟨u, k, run, hk, fu, r125u, log⟩ := acceptCandidate_path (p := p) R accepted ok.1 ok.2.2.1 bW xW
        (by dsimp [atBest]; omega) (by dsimp [atBest]; omega) (by dsimp [atBest]; omega) (by dsimp [atBest]; omega)
        (by unfold payloadEnd; omega) cHi
        regs.one regs.zero regs.two regs.dim regs.handleDim regs.log regs.vecLen
        (regs.vectorAt.trans (congrArg Int.ofNat hAtX)) r117 cres.coordinates r125 regs.headLen
        read.incumbent read.proposal (cres.words accepted) jrep
      exact ⟨u, 1 + k, Steps.ifTrue (r := 3) (by change 0 < m 3; simp [flag1]) ctrl
        (flag1 ▸ addressWord (p.window a) (n := 1) (by omega)) run, by omega, fu,
        by dsimp [chosenAddr, cond]; simp [accepted, r125u], log⟩
    · have flag0 : m 3 = 0 := by simp [cres.flag, accepted]
      have notCond : ¬ cond := fun h => accepted ⟨h.1, h.2.1⟩
      exact ⟨m.update ctl 1, 3, Steps.ifFalse (r := 3) (by change ¬0 < m 3; simp [flag0]) ctrl
        (flag0 ▸ Nat.zero_le _) (Steps.skip (p.window a) m), by omega,
        (SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide)) _,
        by simp only [chosenAddr, ite_eq_right notCond, Finsupp.update_apply, show (125 : ℕ) ≠ ctl by rw [control_eq]; omega, ite_false]; exact r125,
        (push_rejected a j x accepted).symm ▸ stored_stable (Small.journal_stored jrep) (SameOutside.update_singleton _ _ _)
          (by intro i _; simp [control_eq]; omega)⟩
  have keepU (i : ℕ) (h : i ∉ acceptCandRegs) (lo : i < p.logBase a) : u i = m i :=
    f1 i (by rw [Finset.mem_union, Prices.logCells, Finset.mem_Ico]; push Not; exact ⟨h, fun _ => by omega⟩)
  have chosenData : Stored u chosenAddr (wordsV chosenVec) := by
    dsimp [chosenAddr, chosenVec]
    split <;> refine stored_stable ?_ f1 (fun i hi => by
      rw [vectorLength] at hi; exact not_mem_acceptCand_of_between (by dsimp [atBest]; omega) (by dsimp [atBest]; omega))
    · exact read.proposal
    · exact read.incumbent
  obtain ⟨v, k2, step2, hk2, f2, pkOut⟩ := publishBest_path (p := p) (a := a) (w := w)
    (srcVec := chosenAddr) (atHandle := payloadEnd w parent - 6) chosenVec ok.1
    (by dsimp [chosenAddr, atBest]; split <;> omega) (by dsimp [chosenAddr, atBest]; split <;> omega)
    (by unfold payloadEnd; omega) (by unfold payloadEnd; omega)
    ((keepU 0 (by decide) (by omega)).trans cres.parent.base)
    ((keepU 1 (by decide) (by omega)).trans cres.parent.brkReg)
    ((keepU 2 (by decide) (by omega)).trans cres.parent.top)
    ((keepU 4 (by decide) (by omega)).trans regs.one)
    ((keepU 5 (by decide) (by omega)).trans regs.zero)
    ((keepU 111 (by decide) (by omega)).trans regs.handleAt)
    ((keepU 114 (by decide) (by omega)).trans regs.vecLen) u125
    ((keepU 141 (by decide) (by omega)).trans regs.handleLen)
    chosenData (by dsimp [chosenVec]; split <;> assumption)
    (stored_stable read.handle f1 (by intro i hi; rw [Amplify.handle_length] at hi; exact not_mem_acceptCand_of_between (by unfold payloadEnd; omega) (by unfold payloadEnd; omega)))
  have jrows : (j.push a.B x).rows.length ≤ p.slots a := by
    by_cases h : x ∈ lattice a.B ∧ x ≠ 0
    · rw [push_accepted a j x h]; have := ok.2.2.1; split <;> [simp; split <;> simp] <;> omega
    · rw [push_rejected a j x h]; exact ok.2.2.1.le
  refine ⟨v, k1 + k2, step1.seq step2, by unfold acceptFee; omega,
    (f1.mono (Finset.union_subset_union_left ((by decide : acceptCandRegs ⊆ Finset.range 258).trans (bankSubset w)))).trans
      (f2.mono Finset.subset_union_left),
    by rw [best_words p a b x]; convert pkOut using 2; dsimp [chosenVec, cond]; split <;> rfl,
    stored_stable logU f2 fun i hi => Finset.disjoint_right.mp (logDisjoint (p := p) ok.1) (by
      rw [Small.journalWords_length] at hi
      have mul : 3 * a.n * (j.push a.B x).rows.length ≤ p.slots a * (3 * a.n) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ jrows
      simp only [Prices.logCells, Prices.indexA, Finset.mem_Ico]; omega)⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
