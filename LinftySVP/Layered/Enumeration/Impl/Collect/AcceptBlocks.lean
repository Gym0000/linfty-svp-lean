import LinftySVP.Layered.Enumeration.Impl.Collect.AcceptSetup
import LinftySVP.Layered.Enumeration.Impl.Collect.Decisions

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical

set_option linter.unusedSimpArgs false

theorem cross_bits {W : Window} {E : ℕ} {a b c d : ℤ}
    (ha : bits a ≤ E) (hb : bits b ≤ E) (hc : bits c ≤ E) (hd : bits d ≤ E)
    (cap : 2 * E + 2 ≤ (W.env 0).width) :
    bits (a * b) ≤ (W.env 0).width ∧ bits (c * d) ≤ (W.env 0).width ∧
      bits (a * b - c * d) ≤ (W.env 0).width := by
  have prodLt {x y : ℤ} (hx : bits x ≤ E) (hy : bits y ≤ E) : (x * y).natAbs < 2 ^ (2 * E) := by
    rw [Int.natAbs_mul, two_mul, pow_add]; exact Nat.mul_lt_mul'' (Nat.size_le.mp hx) (Nat.size_le.mp hy)
  have hab := prodLt ha hb; have hcd := prodLt hc hd
  have hsub : (a * b - c * d).natAbs < 2 ^ (2 * E + 1) := by
    have := Int.natAbs_sub_le (a * b) (c * d); rw [pow_succ]; omega
  exact ⟨(Nat.size_le.mpr hab).trans (by omega), (Nat.size_le.mpr hcd).trans (by omega),
    (Nat.size_le.mpr hsub).trans (by omega)⟩

def readRadiusWrites : Finset ℕ := {120, 121, 122, 123, 124, 137, 138}

private def rr1 : Ops := [.add 121 23 5, .add 122 24 5, .add 120 113 4, .load 120 120]
private def rr2 : Ops := [.add 123 113 6, .load 123 123, .add 124 113 6, .add 124 124 4, .load 124 124]
private def rr3 : Ops := [.mul 137 121 124, .mul 138 123 122, .sub 137 137 138]

theorem readRadius_path {W : Window} {b used E : ℕ} {m : Memory} (xNorm rho : ℚ)
    (lo : 257 < b) (hi : b + 4 ≤ W.hi) (usedHi : used ≤ W.hi)
    (one : m 4 = 1) (zero : m 5 = 0) (two : m 6 = 2) (log : m 113 = b)
    (xNum : m 23 = xNorm.num) (xDen : m 24 = xNorm.den)
    (mUsed : m (b + 1) = used) (mNum : m (b + 2) = rho.num) (mDen : m (b + 3) = rho.den)
    (hxn : bits xNorm.num ≤ E) (hxd : bits (xNorm.den : ℤ) ≤ E)
    (hrn : bits rho.num ≤ E) (hrd : bits (rho.den : ℤ) ≤ E)
    (cap : 2 * E + 2 ≤ (W.env 0).width) :
    Path W readRadiusWrites (block readRadius) m 12
      (fun u => u 120 = used ∧ u 121 = xNorm.num ∧ u 122 = xNorm.den ∧
        u 137 = xNorm.num * rho.den - rho.num * xNorm.den ∧
        bits (u 137) ≤ (W.env 0).width) := by
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wxn : bits xNorm.num ≤ (W.env 0).width := hxn.trans (by omega)
  have wxd : bits (xNorm.den : ℤ) ≤ (W.env 0).width := hxd.trans (by omega)
  have wrn : bits rho.num ≤ (W.env 0).width := hrn.trans (by omega)
  have wrd : bits (rho.den : ℤ) ≤ (W.env 0).width := hrd.trans (by omega)
  have wused : addressBits used ≤ (W.env 0).width := addressWord W usedHi
  have t1 : ((b : ℤ) + 1).toNat = b + 1 := by omega
  have t2 : ((b : ℤ) + 2).toNat = b + 2 := by omega
  have t3 : ((b : ℤ) + 2 + 1).toNat = b + 3 := by omega
  have hnb (r k : ℕ) (hr : r ≤ 257) : b + k ≠ r := by omega
  have s1 : safeBlock W rr1 m := by
    collect_eval [rr1, one, zero, log, xNum, xDen, mUsed, w0, wxn, wxd, wused, t1, hnb, Nat.reduceLeDiff]
  have w1 : writesIn ({120, 121, 122} : Finset ℕ) rr1 m := by collect_eval [rr1]
  generalize hu1 : evalBlock rr1 m = u1
  have f1 : SameOutside ({120, 121, 122} : Finset ℕ) m u1 := hu1 ▸ evalBlock_frame w1
  have u1_4 : u1 4 = 1 := (f1 4 (by decide)).trans one
  have u1_6 : u1 6 = 2 := (f1 6 (by decide)).trans two
  have u1_113 : u1 113 = b := (f1 113 (by decide)).trans log
  have u1_b2 : u1 (b + 2) = rho.num := (f1 (b + 2) (by simp; omega)).trans mNum
  have u1_b3 : u1 (b + 3) = rho.den := (f1 (b + 3) (by simp; omega)).trans mDen
  have u1_120 : u1 120 = used := by rw [← hu1]; collect_eval [rr1, one, zero, log, xNum, xDen, mUsed, t1, hnb, Nat.reduceLeDiff]
  have u1_121 : u1 121 = xNorm.num := by rw [← hu1]; collect_eval [rr1, one, zero, log, xNum, xDen]
  have u1_122 : u1 122 = xNorm.den := by rw [← hu1]; collect_eval [rr1, one, zero, log, xNum, xDen]
  have s2 : safeBlock W rr2 u1 := by
    collect_eval [rr2, u1_4, u1_6, u1_113, u1_b2, u1_b3, wrn, wrd, t2, t3, hnb, Nat.reduceLeDiff]
  have w2 : writesIn ({123, 124} : Finset ℕ) rr2 u1 := by collect_eval [rr2]
  generalize hu2 : evalBlock rr2 u1 = u2
  have f2 : SameOutside ({123, 124} : Finset ℕ) u1 u2 := hu2 ▸ evalBlock_frame w2
  have u2_121 : u2 121 = xNorm.num := (f2 121 (by decide)).trans u1_121
  have u2_122 : u2 122 = xNorm.den := (f2 122 (by decide)).trans u1_122
  have u2_123 : u2 123 = rho.num := by rw [← hu2]; collect_eval [rr2, u1_4, u1_6, u1_113, u1_b2, u1_b3, t2, t3, hnb, Nat.reduceLeDiff]
  have u2_124 : u2 124 = rho.den := by rw [← hu2]; collect_eval [rr2, u1_4, u1_6, u1_113, u1_b2, u1_b3, t2, t3, hnb, Nat.reduceLeDiff]
  obtain ⟨wc1, wc2, wcd⟩ := cross_bits (W := W) hxn hrd hrn hxd cap
  have s3 : safeBlock W rr3 u2 := by
    collect_eval [rr3, u2_121, u2_122, u2_123, u2_124, wxn, wxd, wrn, wrd, wc1, wc2, wcd]
  let u3 := evalBlock rr3 u2
  have f3 : SameOutside ({137, 138} : Finset ℕ) u2 u3 := evalBlock_frame (by collect_eval [rr3])
  have run : Steps W (block readRadius) m u3 12 :=
    steps_append_eq (xs := rr1 ++ rr2) (ys := rr3) rfl (safeBlock_append s1 (hu1.symm ▸ s2)) s3
      (by rw [evalBlock_append, hu1, hu2])
  have u3_137 : u3 137 = xNorm.num * rho.den - rho.num * xNorm.den := by
    collect_eval [u3, rr3, u2_121, u2_122, u2_123, u2_124]
  exact ⟨u3, 12, run, le_rfl,
    (f1.mono (by decide)).trans ((f2.mono (by decide)).trans (f3.mono (by decide))),
    (f3 120 (by decide)).trans ((f2 120 (by decide)).trans u1_120),
    (f3 121 (by decide)).trans u2_121, (f3 122 (by decide)).trans u2_122,
    u3_137, u3_137.symm ▸ wcd⟩

private def ra1 : Ops := [.add 119 114 112, .mul 119 120 119]
private def ra2 : Ops := [.add 119 119 142, .add 119 113 119]

theorem rowAddress_path {W : Window} {b used n : ℕ} {m : Memory}
    (lo : 257 < b) (hi : b + 4 + (used + 1) * (3 * n) ≤ W.hi) (usedHi : used ≤ W.hi)
    (r112 : m 112 = n) (r113 : m 113 = b) (r114 : m 114 = (2 * n : ℕ))
    (r120 : m 120 = used) (r142 : m 142 = 4) :
    Path W ({119} : Finset ℕ) (block rowAddress) m 4
      (fun u => u 119 = (b + 4 + used * (3 * n) : ℕ)) := by
  have hsplit : (used + 1) * (3 * n) = used * (3 * n) + 3 * n := by ring
  have eprod : (used : ℤ) * ((2 * (n : ℤ)) + (n : ℤ)) = ((used * (3 * n) : ℕ) : ℤ) := by push_cast; ring
  have s1 : safeBlock W ra1 m := by collect_eval [ra1, r112, r114, r120, eprod]
  generalize hu1 : evalBlock ra1 m = u1
  have f1 : SameOutside ({119} : Finset ℕ) m u1 := hu1 ▸ evalBlock_frame (by collect_eval [ra1])
  have u1_113 : u1 113 = b := (f1 113 (by decide)).trans r113
  have u1_142 : u1 142 = 4 := (f1 142 (by decide)).trans r142
  have u1_119 : u1 119 = (used * (3 * n) : ℕ) := by rw [← hu1]; collect_eval [ra1, r112, r114, r120, eprod]
  have s2 : safeBlock W ra2 u1 := by
    generalize hoff : used * (3 * n) = off at u1_119 hsplit
    collect_eval [ra2, u1_113, u1_142, u1_119]
  refine ⟨evalBlock ra2 u1, 4, steps_append_eq rfl s1 s2 hu1, le_rfl,
    f1.trans (evalBlock_frame (by collect_eval [ra2])), ?_⟩
  collect_eval [ra2, u1_113, u1_142, u1_119]

theorem finishAppend_path {W : Window} {b used : ℕ} {diff : ℤ} {m : Memory}
    (lo : 257 < b) (hi : b + 4 ≤ W.hi) (usedHi : used + 1 ≤ W.hi)
    (one : m 4 = 1) (zero : m 5 = 0) (log : m 113 = b) (cnt : m 120 = used)
    (r137 : m 137 = diff) (wdiff : bits diff ≤ (W.env 0).width) :
    Path W ({123, 124, 138, b + 1} : Finset ℕ) (block finishAppend) m 4
      (fun u => u (b + 1) = (used + 1 : ℕ) ∧ u 138 = -diff ∧ bits (u 138) ≤ (W.env 0).width) := by
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wneg : bits (-diff) ≤ (W.env 0).width := by simpa [Small.bits_neg_word] using wdiff
  have t1 : ((b : ℤ) + 1).toNat = b + 1 := by omega
  have nb (r : ℕ) (hr : r ≤ 257) : r ≠ b + 1 := by omega
  have nb' : b + 1 ≠ 138 := by omega
  apply Path.block (paid := by decide)
  · collect_eval [finishAppend, one, zero, log, cnt, r137, w0, wdiff, wneg, t1, nb, Nat.reduceLeDiff]
  · collect_eval [finishAppend, one, zero, log, cnt, r137, t1]
  · have h138 : evalBlock finishAppend m 138 = -diff := by
      collect_eval [finishAppend, one, zero, log, cnt, r137, t1, nb, nb', Nat.reduceLeDiff]
    exact ⟨by collect_eval [finishAppend, one, zero, log, cnt, r137, t1, nb, nb', Nat.reduceLeDiff],
      h138, h138.symm ▸ wneg⟩

private def se1 : Ops := [.store 113 120, .add 123 113 6]
private def se2 : Ops := [.store 123 121, .add 123 123 4, .store 123 122]

theorem startEpoch_path {W : Window} {b used : ℕ} {num den : ℤ} {m : Memory}
    (lo : 257 < b) (hi : b + 4 ≤ W.hi) (usedHi : used ≤ W.hi)
    (one : m 4 = 1) (two : m 6 = 2) (log : m 113 = b)
    (cnt : m 120 = used) (r121 : m 121 = num) (r122 : m 122 = den)
    (wnum : bits num ≤ (W.env 0).width) (wden : bits den ≤ (W.env 0).width) :
    Path W ({123, b, b + 2, b + 3} : Finset ℕ) (block startEpoch) m 5
      (fun u => u b = used ∧ u (b + 2) = num ∧ u (b + 3) = den) := by
  have wused : addressBits used ≤ (W.env 0).width := addressWord W usedHi
  have hne (r : ℕ) (hr : r ≤ 257) : r ≠ b := by omega
  have hne2 (r : ℕ) (hr : r ≤ 257) : r ≠ b + 2 := by omega
  have t2 : ((b : ℤ) + 2).toNat = b + 2 := by omega
  have t3 : ((b : ℤ) + 2 + 1).toNat = b + 3 := by omega
  have s1 : safeBlock W se1 m := by collect_eval [se1, two, log, cnt, wused, hne, Nat.reduceLeDiff]
  have w1 : writesIn ({123, b} : Finset ℕ) se1 m := by collect_eval [se1, log]
  generalize hu1 : evalBlock se1 m = u1
  have f1 : SameOutside ({123, b} : Finset ℕ) m u1 := hu1 ▸ evalBlock_frame w1
  have u1_4 : u1 4 = 1 := (f1 4 (by simp; omega)).trans one
  have u1_121 : u1 121 = num := (f1 121 (by simp; omega)).trans r121
  have u1_122 : u1 122 = den := (f1 122 (by simp; omega)).trans r122
  have u1_b : u1 b = used := by rw [← hu1]; collect_eval [se1, log, cnt, hne, Nat.reduceLeDiff]
  have u1_123 : u1 123 = (b + 2 : ℕ) := by rw [← hu1]; collect_eval [se1, two, log, cnt, hne, Nat.reduceLeDiff]
  have s2 : safeBlock W se2 u1 := by
    collect_eval [se2, u1_4, u1_121, u1_122, u1_123, wnum, wden, t2, t3, hne2, Nat.reduceLeDiff]
  have w2 : writesIn ({123, b + 2, b + 3} : Finset ℕ) se2 u1 := by collect_eval [se2, u1_4, u1_123]
  let u2 := evalBlock se2 u1
  have f2 : SameOutside ({123, b + 2, b + 3} : Finset ℕ) u1 u2 := evalBlock_frame w2
  refine ⟨u2, 5, steps_append_eq rfl s1 s2 hu1, le_rfl,
    (f1.mono (by intro i h; simp at h ⊢; omega)).trans (f2.mono (by intro i h; simp at h ⊢; omega)),
    (f2 b (by simp; omega)).trans u1_b, ?_, ?_⟩
  · have nb23 : b + 2 ≠ b + 3 := by omega
    collect_eval [u2, se2, u1_4, u1_121, u1_122, u1_123, hne2, Nat.reduceLeDiff, nb23]
  · have t23 : ((b + 2 : ℕ) + 1 : ℤ).toNat = b + 3 := by omega
    collect_eval [u2, se2, u1_4, u1_121, u1_122, u1_123, hne2, Nat.reduceLeDiff, t23]

theorem compareIncumbent_path {W : Window} {E : ℕ} {m : Memory} (bNorm xNorm : ℚ)
    (bNum : m 23 = bNorm.num) (bDen : m 24 = bNorm.den)
    (xNum : m 121 = xNorm.num) (xDen : m 122 = xNorm.den)
    (hbn : bits bNorm.num ≤ E) (hbd : bits (bNorm.den : ℤ) ≤ E)
    (hxn : bits xNorm.num ≤ E) (hxd : bits (xNorm.den : ℤ) ≤ E)
    (cap : 2 * E + 2 ≤ (W.env 0).width) (top : 257 < W.hi) :
    Path W ({137, 138} : Finset ℕ) (block compareIncumbent) m 3
      (fun u => u 137 = bNorm.num * xNorm.den - xNorm.num * bNorm.den ∧
        bits (u 137) ≤ (W.env 0).width) := by
  obtain ⟨wc1, wc2, wcd⟩ := cross_bits (W := W) hbn hxd hxn hbd cap
  have wbn : bits bNorm.num ≤ (W.env 0).width := hbn.trans (by omega)
  have wbd : bits (bNorm.den : ℤ) ≤ (W.env 0).width := hbd.trans (by omega)
  have wxn : bits xNorm.num ≤ (W.env 0).width := hxn.trans (by omega)
  have wxd : bits (xNorm.den : ℤ) ≤ (W.env 0).width := hxd.trans (by omega)
  apply Path.block (paid := by decide)
  · collect_eval [compareIncumbent, bNum, bDen, xNum, xDen, wbn, wbd, wxn, wxd, wc1, wc2, wcd]
  · collect_eval [compareIncumbent]
  · have h137 : evalBlock compareIncumbent m 137 = bNorm.num * xNorm.den - xNorm.num * bNorm.den := by
      collect_eval [compareIncumbent, bNum, bDen, xNum, xDen]
    exact ⟨h137, h137.symm ▸ wcd⟩

theorem chooseBest_path {W : Window} {m : Memory} {atX atBest : ℕ} {diff : ℤ}
    (top : 257 < W.hi) (xHi : atX ≤ W.hi)
    (zero : m 5 = 0) (r116 : m 116 = atX) (r125 : m 125 = atBest)
    (r137 : m 137 = diff) (wdiff : bits diff ≤ (W.env 0).width) :
    Path W ({125, 256} : Finset ℕ) (.ifPos 137 (.atom (.add 125 116 5)) .skip) m 3
      (fun u => u 125 = ((if 0 < diff then atX else atBest : ℕ) : ℤ)) := by
  have ctrl : ctl < W.hi := by rw [control_eq]; omega
  by_cases pos : 0 < diff
  · have safe : safeOp W m ((Named.Op.add (125 : Fin 256) 116 5).lower bank 0) := by
      collect_eval [zero, r116, (Nat.zero_le _ : bits (0 : ℤ) ≤ (W.env 0).width), addressWord W xHi]
    have step : Steps W (.atom (.add 125 116 5)) m (m.update 125 atX) 1 := by
      simpa [Named.Op.lower, regAddr, Op.eval, zero, r116] using
        Steps.atom (Named.Op.add (125 : Fin 256) 116 5) (by intro d e; cases e) safe
    exact ⟨m.update 125 atX, 2, Steps.ifTrue (r := 137) (r137.symm ▸ pos) ctrl (r137.symm ▸ wdiff) step,
      by decide, (SameOutside.refl _ _).update (by decide) _, by simp [pos]⟩
  · exact ⟨m.update ctl 1, 3,
      Steps.ifFalse (r := 137) (r137.symm ▸ pos) ctrl (r137.symm ▸ wdiff) (Steps.skip W m),
      le_rfl, (SameOutside.refl _ _).update (by decide) _, by simp [control_eq, pos, r125]⟩

theorem publishBest_path {p : Prices} {a : Input} {w : Window} {m : Memory}
    {srcVec atHandle : ℕ} (v : Vec a.n)
    (hi : w.hi ≤ (rootWindow a).hi)
    (srcOrder : w.ptr + 1 ≤ srcVec) (srcHi : srcVec + 2 * a.n ≤ w.hi)
    (handleOrder : w.ptr + 1 + 2 * a.n ≤ atHandle) (handleHi : atHandle + 6 ≤ w.hi)
    (r0 : m 0 = w.ptr) (r1 : m 1 = 257) (r2 : m 2 = w.hi)
    (r4 : m 4 = 1) (r5 : m 5 = 0)
    (r111 : m 111 = atHandle) (r114 : m 114 = (2 * a.n : ℕ))
    (r125 : m 125 = srcVec) (r141 : m 141 = 6)
    (vecData : Stored m srcVec (wordsV v)) (vecW : WordBound a (wordsV v))
    (handleData : Stored m atHandle (p.handle a)) :
    Path (p.window a) (footprint w) publishBest m (16 * a.n + 69)
      (fun u => PacketData w (wordsV v ++ p.handle a) u) := by
  have above := w.above; have gl := globalHi p a hi; have width := payload_width p a
  have s0 : safeBlock (p.window a) [.add 150 0 4, .add 151 150 114] m := by collect_eval [r0, r4, r114]
  let t1 := evalBlock [.add 150 0 4, .add 151 150 114] m
  have f1 : SameOutside ({150, 151} : Finset ℕ) m t1 := evalBlock_frame (by collect_eval [])
  obtain ⟨t2, cp1, f2, vecCopied⟩ := copyFrom_path (W := p.window a) (src := srcVec) (dst := w.ptr + 1)
    (xs := wordsV v) 125 150 114 (by decide) (by decide) (by decide)
    ((f1 5 (by decide)).trans r5) ((f1 125 (by decide)).trans r125) (by collect_eval [t1, r0, r4])
    (by change t1 114 = ((wordsV v).length : ℤ); rw [vectorLength]; exact (f1 114 (by decide)).trans r114)
    (by omega) (by omega) (by rw [vectorLength]; omega) (by rw [vectorLength]; omega)
    (Or.inl srcOrder) (stored_stable vecData f1 (by intro i _; simp; omega))
    (fun z hz => (vecW z hz).trans (by omega))
  have t2_keep (i : ℕ) (h1 : i ∉ Copy.bankWrites) (h2 : i < w.ptr + 1 ∨ w.ptr + 1 + 2 * a.n ≤ i) :
      t2 i = t1 i := f2 i (by simp [Copy.writes, vectorLength, h1, Finset.mem_Ico]; omega)
  have t2_handle : Stored t2 atHandle (p.handle a) :=
    stored_stable (stored_stable handleData f1 (by intro i _; simp; omega)) f2
      (by intro i _; simp [Copy.writes, Copy.bankWrites, vectorLength, Finset.mem_Ico]; omega)
  obtain ⟨t3, cp2, f3, handleCopied⟩ := copyFrom_path (W := p.window a) (src := atHandle)
    (dst := w.ptr + 1 + 2 * a.n) (xs := p.handle a) 111 151 141 (by decide) (by decide) (by decide)
    ((t2_keep 5 (by decide) (by omega)).trans ((f1 5 (by decide)).trans r5))
    ((t2_keep 111 (by decide) (by omega)).trans ((f1 111 (by decide)).trans r111))
    ((t2_keep 151 (by decide) (by omega)).trans (by collect_eval [t1, r0, r4, r114]))
    (by change t2 141 = ((p.handle a).length : ℤ); rw [Amplify.handle_length]
        exact (t2_keep 141 (by decide) (by omega)).trans ((f1 141 (by decide)).trans r141))
    (by omega) (by omega) (by rw [Amplify.handle_length]; omega) (by rw [Amplify.handle_length]; omega)
    (Or.inl handleOrder) t2_handle (fun z hz => p.handle_bits_zero a hz)
  have t3_reg (i : ℕ) (h1 : i ∉ Copy.bankWrites) (h2 : i ≠ 150 ∧ i ≠ 151) (h3 : i < w.ptr + 1) :
      t3 i = m i :=
    (f3 i (by simp [Copy.writes, Amplify.handle_length, h1, Finset.mem_Ico]; omega)).trans
      ((t2_keep i h1 (Or.inl h3)).trans (f1 i (by simp [h2.1, h2.2])))
  have t3_payload : Stored t3 (w.ptr + 1) (wordsV v ++ p.handle a) :=
    stored_append (stored_stable vecCopied f3 (by
      intro i hi; rw [vectorLength] at hi
      simp [Copy.writes, Copy.bankWrites, Amplify.handle_length, Finset.mem_Ico]; omega))
      (by rw [vectorLength]; exact handleCopied)
  have plen : (wordsV v ++ p.handle a).length = 2 * a.n + 6 := by simp [vectorLength, Amplify.handle_length]
  have h114 : t3 114 = (2 * a.n : ℕ) := (t3_reg 114 (by decide) (by decide) (by omega)).trans r114
  have h141 : t3 141 = 6 := (t3_reg 141 (by decide) (by decide) (by omega)).trans r141
  have s_add : safeBlock (p.window a) [.add 21 114 141] t3 := by collect_eval [h114, h141]
  let t4 := evalBlock [.add 21 114 141] t3
  have f4 : SameOutside ({21} : Finset ℕ) t3 t4 := evalBlock_frame (by collect_eval [])
  have t4_21 : t4 21 = ((wordsV v ++ p.handle a).length : ℤ) := by rw [plen]; collect_eval [t4, h114, h141]
  obtain ⟨s_pub, f_pub, pk_out⟩ := publish_path (W := p.window a) (w := w) (xs := wordsV v ++ p.handle a)
    gl (by omega)
    ((f4 0 (by decide)).trans ((t3_reg 0 (by decide) (by decide) (by omega)).trans r0))
    ((f4 1 (by decide)).trans ((t3_reg 1 (by decide) (by decide) (by omega)).trans r1))
    ((f4 2 (by decide)).trans ((t3_reg 2 (by decide) (by decide) (by omega)).trans r2))
    ((f4 4 (by decide)).trans ((t3_reg 4 (by decide) (by decide) (by omega)).trans r4))
    t4_21 (stored_stable t3_payload f4 (by intro i _; simp; omega))
  refine ⟨evalBlock publishPacket t4, 2 + ((8 * (wordsV v).length + 7) + ((8 * (p.handle a).length + 7) + 5)),
    (Steps.block _ s0).seq (cp1.seq (cp2.seq (block_append_step s_add s_pub))),
    by rw [vectorLength, Amplify.handle_length]; omega,
    (f1.mono ((by decide : ({150, 151} : Finset ℕ) ⊆ Finset.range 258).trans (bankSubset w))).trans
      ((f2.mono (Copy.writes_subset (by omega) (by rw [vectorLength]; omega))).trans
        ((f3.mono (Copy.writes_subset (by omega) (by rw [Amplify.handle_length]; omega))).trans
          ((f4.mono ((by decide : ({21} : Finset ℕ) ⊆ Finset.range 258).trans (bankSubset w))).trans f_pub))),
    pk_out⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
