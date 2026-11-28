import LinftySVP.Layered.Enumeration.Impl.Basic.Layout
import LinftySVP.Layered.Enumeration.Impl.Amplify.Handle
import LinftySVP.Layered.Impl.Basic.StartPath

/-! Deterministic paths on `p.window a` for `scalesStart`, `scaleNext`, and `scalesEnd`.
`scalesStart` and `scaleNext` execute within the local window `w` without reading
`p.handle a`, then lift to `p.window a` via `liftSteps`. `scalesEnd` invokes
`Amplify.returnHandle_path` with `rewind = 0` directly on `p.window a`. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Basic

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model
open Main.Impl.Kit Main.Impl.Basic Main.Impl.Merge
open Main.Impl.Leaf.Copy (Stored)

local macro "trace_valid" : tactic => `(tactic|
  ((repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip))

def estartCost (a : Input) : ℕ := 34 * a.S + 21 * a.n + 143

theorem sized_seeded_of_handle {p : Prices} {a : Input} {w : Window}
    (fit : sized w a (treeDepth a.n + 20) (seeded a ++ p.handle a)) :
    sized w a (treeDepth a.n + 20) (seeded a) := by
  refine ⟨?_, fit.2⟩
  have h1 := fit.1
  simp only [List.length_append, Prices.handle, List.length_cons, List.length_nil] at h1
  omega

private theorem shrink_block {w : Window} {m : Memory} {P l : ℕ}
    (above : 257 < P) (room : P + l + 7 ≤ w.hi)
    (base : m 0 = P) (brkReg : m 1 = 257)
    (head : m P = ((l + 6 : ℕ) : ℤ)) (brk : m 257 = ((P + l + 7 : ℕ) : ℤ)) :
    let u := evalBlock shrinkOps m
    Steps w (Layered.block shrinkOps) m u 7 ∧
      SameOutside ({10, 11, P, 257} : Finset ℕ) m u ∧
      u P = (l : ℤ) ∧ u 257 = ((P + l + 1 : ℕ) : ℤ) := by
  let tr : List Words.Instruction :=
    [.lit 10 6, .load 11 0 P (l + 6), .sub 11 11 10 (l + 6) 6, .store 0 11 P l,
     .load 11 1 257 (P + l + 7), .sub 11 11 10 (P + l + 7) 6, .store 1 11 257 (P + l + 1)]
  have ok : Words.valid w ({10, 11, P, 257} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, base, brkReg, head, brk] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock shrinkOps m = _ at e
  refine ⟨Steps.block shrinkOps safe, evalBlock_frame fr, ?_, ?_⟩
  all_goals
    rw [e]
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
       Finsupp.update_apply] <;> trace_valid

private theorem tail_a6 {w : Window} {m : Memory} {P l cp : ℕ}
    (above : 257 < P) (room : P + l + 7 < w.hi) (cpHi : cp ≤ w.hi)
    (base : m 0 = P) (head : m P = l) (child : m 64 = cp) :
    let u := evalBlock tailA6 m
    Steps w (Layered.block tailA6) m u 6 ∧
      SameOutside ({9, 10, 11, 12, P + l + 7} : Finset ℕ) m u ∧
      u (P + l + 7) = cp ∧ u 10 = 1 ∧ u 12 = (P + l + 7 : ℕ) := by
  let tr : List Words.Instruction :=
    [.lit 10 1, .lit 9 7, .load 11 0 P l, .add 12 0 11 P l,
     .add 12 12 9 (P + l) 7, .store 12 64 (P + l + 7) cp]
  have ok : Words.valid w ({9, 10, 11, 12, P + l + 7} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, base, head, child] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock tailA6 m = _ at e
  refine ⟨Steps.block tailA6 safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
     Finsupp.update_apply] <;> trace_valid

private theorem tail_d6 {w : Window} {m : Memory} {P n q len : ℕ} (sq : n * n = q)
    (above : 257 < P) (room : P + 1 + (q + q) + 5 < w.hi) (lenHi : len ≤ w.hi)
    (base : m 0 = P) (one : m 10 = 1) (dim : m (P + 1) = n)
    (count : m (P + 1 + (q + q) + 5) = len) :
    let u := evalBlock tailD m
    Steps w (Layered.block tailD) m u 8 ∧ SameOutside ({21, 22, 23, 24, 25, 26} : Finset ℕ) m u ∧
      u 22 = n ∧ u 24 = (P + 1 + (q + q) + 5 : ℕ) ∧ u 26 = len := by
  have nq : n ≤ q := by rw [← sq]; exact Nat.le_mul_self n
  let tr : List Words.Instruction :=
    [.add 21 0 10 P 1, .load 22 21 (P + 1) n, .mul 23 22 22 n n, .add 23 23 23 q q,
     .add 24 21 23 (P + 1) (q + q), .lit 25 5, .add 24 24 25 (P + 1 + (q + q)) 5,
     .load 26 24 (P + 1 + (q + q) + 5) len]
  have ok : Words.valid w ({21, 22, 23, 24, 25, 26} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, base, one, dim, count, sq] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock tailD m = _ at e
  refine ⟨Steps.block tailD safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
     Finsupp.update_apply] <;> trace_valid

private theorem tail_b6 {w : Window} {m : Memory} {sv c6 len : ℕ} (high : 257 < sv)
    (room : sv + 4 < w.hi) (c6Hi : c6 + 1 ≤ w.hi) (lenHi : len ≤ w.hi)
    (spill : m 12 = sv) (one : m 10 = 1) (cnt : m 24 = c6) (cntv : m 26 = len) :
    let u := evalBlock tailB m
    Steps w (Layered.block tailB) m u 10 ∧
      SameOutside ({27, 28, 29, sv + 1, sv + 2, sv + 3, sv + 4} : Finset ℕ) m u ∧
      u (sv + 1) = len ∧ u (sv + 2) = (c6 + 1 : ℕ) ∧ u (sv + 3) = 0 ∧ u (sv + 4) = 0 ∧
      u 27 = (c6 + 1 : ℕ) ∧ u 28 = (sv + 4 : ℕ) ∧ u 29 = 0 := by
  let tr : List Words.Instruction :=
    [.add 27 24 10 c6 1, .add 28 12 10 sv 1, .store 28 26 (sv + 1) len,
     .add 28 28 10 (sv + 1) 1, .store 28 27 (sv + 2) (c6 + 1), .lit 29 0,
     .add 28 28 10 (sv + 2) 1, .store 28 29 (sv + 3) 0,
     .add 28 28 10 (sv + 3) 1, .store 28 29 (sv + 4) 0]
  have ok : Words.valid w ({27, 28, 29, sv + 1, sv + 2, sv + 3, sv + 4} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, spill, one, cnt, cntv] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock tailB m = _ at e
  refine ⟨Steps.block tailB safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
     Finsupp.update_apply] <;> trace_valid

private theorem tail_c6 {w : Window} {m : Memory} {sv c7 len n : ℕ} (bank : 256 < w.hi)
    (room : c7 + len + len ≤ w.hi) (svHi : sv + 5 ≤ w.hi) (nHi : n + n ≤ w.hi)
    (h26 : m 26 = len) (h29 : m 29 = 0) (h27 : m 27 = (c7 : ℕ))
    (h28 : m 28 = (sv + 4 : ℕ)) (one : m 10 = 1) (dim : m 22 = n) :
    let u := evalBlock tailC m
    Steps w (Layered.block tailC) m u 5 ∧ SameOutside ({4, 16, 17, 18} : Finset ℕ) m u ∧
      u 4 = len ∧ u 16 = (c7 + len + len : ℕ) ∧ u 17 = (sv + 5 : ℕ) ∧ u 18 = (n + n : ℕ) := by
  let tr : List Words.Instruction :=
    [.add 4 26 29 len 0, .add 16 27 26 c7 len, .add 16 16 26 (c7 + len) len,
     .add 17 28 10 (sv + 4) 1, .add 18 22 22 n n]
  have ok : Words.valid w ({4, 16, 17, 18} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, h26, h29, h27, h28, one, dim] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock tailC m = _ at e
  refine ⟨Steps.block tailC safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
     Finsupp.update_apply] <;> trace_valid

set_option maxHeartbeats 500000 in
private theorem start_tail6 {w : Window} {m : Memory} {n q count len child : ℕ} {iw : List ℤ}
    (square : n * n = q) (lenEq : len = 6 + 2 * q + 2 * count + iw.length)
    (wordLen : iw.length = 2 * n) (room : w.ptr + len + 7 + 5 + iw.length ≤ w.hi)
    (childHi : child ≤ w.hi) (base : m 0 = w.ptr) (head : m w.ptr = len)
    (dim : m (w.ptr + 1) = n) (countMem : m (w.ptr + 1 + (q + q) + 5) = count)
    (childMem : m 64 = child)
    (data : Stored m (w.ptr + 1 + (q + q) + 5 + 1 + count + count) iw)
    (width : ∀ z ∈ iw, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w startTail6 m u (6 + (8 + (10 + (5 + (8 * iw.length + 4))))) ∧
      SameOutside (Finset.Ico 3 257 ∪ Finset.Ico (w.ptr + len + 7) (w.ptr + len + 7 + 5 + iw.length)) m u ∧
      Stored u (w.ptr + len + 7)
        ([(child : ℤ), (count : ℤ), (w.ptr + 1 + (q + q) + 5 + 1 : ℕ), 0, 0] ++ iw) ∧
      u 4 = count := by
  have above := w.above
  set sv := w.ptr + len + 7 with svEq
  set cnt := w.ptr + 1 + (q + q) + 5 with cntEq
  obtain ⟨sa, fa, a0, a10, a12⟩ := tail_a6 (m := m) above (by omega) childHi base head childMem
  let va := evalBlock tailA6 m
  have ka (i : ℕ) (h : i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ sv) : va i = m i :=
    fa i (by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using h)
  obtain ⟨sd, fd, d22, d24, d26⟩ := tail_d6 (w := w) (m := va) (q := q)
    square above (by omega) (by omega) ((ka 0 (by omega)).trans base) a10
    ((ka _ (by omega)).trans dim) ((ka cnt (by omega)).trans countMem)
  let vd := evalBlock tailD va
  have kd (i : ℕ) (h : i < 21 ∨ 26 < i) : vd i = va i :=
    fd i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  obtain ⟨sb, fb, b1, b2, b3, b4, b27, b28, b29⟩ := tail_b6 (w := w) (m := vd) (sv := sv) (c6 := cnt)
    (by omega) (by omega) (by omega) (by omega) ((kd 12 (by omega)).trans a12)
    ((kd 10 (by omega)).trans a10) d24 d26
  let vb := evalBlock tailB vd
  have kb (i : ℕ) (reg : i < 27 ∨ 29 < i) (spill : i ≤ sv ∨ sv + 4 < i) : vb i = vd i :=
    fb i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  obtain ⟨sc, fc, c4, c16, c17, c18⟩ := tail_c6 (w := w) (m := vb) (sv := sv) (c7 := cnt + 1)
    (len := count) (n := n) (by omega) (by omega) (by omega) (by omega)
    ((kb 26 (by omega) (by omega)).trans d26) b29 b27 b28
    (by rw [kb 10 (by omega) (by omega), kd 10 (by omega)]; exact a10)
    ((kb 22 (by omega) (by omega)).trans d22)
  let vc := evalBlock tailC vb
  have kc (i : ℕ) (h : 20 < i) : vc i = vb i :=
    fc i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have source : Stored vc (cnt + 1 + count + count) iw := by
    refine stored_keep (m := m) data ?_
    intro i lo hi
    rw [kc i (by omega), kb i (by omega) (by omega), kd i (by omega), ka i (by omega)]
  obtain ⟨u, copy, copyFrame, copied⟩ := Main.Impl.Leaf.Copy.path (xs := iw) (m := vc)
    (src := cnt + 1 + count + count) (dst := sv + 5)
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    ⟨c16, c17, by rw [c18, wordLen]; omega⟩ source width
  have copyRegs : Main.Impl.Leaf.Copy.bankWrites ⊆ Finset.Ico 3 257 := by decide
  have keep (i : ℕ) (lo : sv ≤ i) (hi : i < sv + 5) : u i = vb i := by
    have outside : ¬ i < 257 := by omega
    have out : i ∉ Main.Impl.Leaf.Copy.bankWrites :=
      fun h => outside (Finset.mem_Ico.mp (copyRegs h)).2
    rw [copyFrame i (Main.Impl.Leaf.Copy.reg_outside out hi), kc i (by omega)]
  have pointer : u sv = (child : ℤ) := by
    rw [keep sv le_rfl (by omega), kb sv (by omega) (by omega), kd sv (by omega)]
    exact a0
  have spill : Stored u sv ([(child : ℤ), (count : ℤ), (cnt + 1 : ℕ), 0, 0] ++ iw) :=
    stored_cons.mpr ⟨pointer,
      stored_cons.mpr ⟨(keep (sv + 1) (by omega) (by omega)).trans b1,
      stored_cons.mpr ⟨(keep (sv + 2) (by omega) (by omega)).trans b2,
      stored_cons.mpr ⟨(keep (sv + 3) (by omega) (by omega)).trans b3,
      stored_cons.mpr ⟨(keep (sv + 4) (by omega) (by omega)).trans b4, copied⟩⟩⟩⟩⟩
  have copyWrites : Main.Impl.Leaf.Copy.writes (sv + 5) iw.length ⊆
      Finset.Ico 3 257 ∪ Finset.Ico sv (sv + 5 + iw.length) := by
    intro i hi
    rcases Finset.mem_union.mp hi with regs | dst
    · exact Finset.mem_union_left _ (copyRegs regs)
    · have bounds := Finset.mem_Ico.mp dst
      exact Finset.mem_union_right _
        (Finset.mem_Ico.mpr ⟨(Nat.le_add_right sv 5).trans bounds.1, bounds.2⟩)
  refine ⟨u, sa.seq (sd.seq (sb.seq (sc.seq copy))), ?_, spill, ?_⟩
  · refine (fa.mono ?_).trans ((fd.mono ?_).trans ((fb.mono ?_).trans
      ((fc.mono ?_).trans (copyFrame.mono copyWrites))))
    all_goals
      intro i hi
      clear * - hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
  · exact (copyFrame 4 (Main.Impl.Leaf.Copy.reg_outside (by decide) (by omega))).trans c4

theorem estart_path {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi) (wd : w.width ≤ (rootWindow a).width)
    (fit : sized w a (treeDepth a.n + 20) (seeded a ++ p.handle a))
    (m : Memory) (pd : PacketData w (seeded a ++ p.handle a) m) :
    ∃ u j, Steps (p.window a) scalesStart m u j ∧ j ≤ estartCost a ∧
      SameOutside (footprint w) m u ∧
      EHome p a w (kid a w) (grid a).length (wordsV (initial a.B a.valid).val) [] u ∧
      u 4 = ((grid a).length : ℤ) := by
  have fitOld := sized_seeded_of_handle fit
  have above := w.above
  have big : w.ptr + (seeded a).length + 1 + (treeDepth a.n + 20) * page a.n a.S ≤ w.hi := fitOld.1
  have pageLe : page a.n a.S ≤ (treeDepth a.n + 20) * page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  have cp := (kid_geometry a w).ptr
  have pr := enumPage_room a
  have hlen_full : (seeded a ++ p.handle a).length = (seeded a).length + 6 := by
    rw [List.length_append]; rfl
  have headFull : m w.ptr = (((seeded a).length + 6 : ℕ) : ℤ) := by
    simpa only [hlen_full] using pd.head
  have brkFull : m 257 = ((w.ptr + (seeded a).length + 7 : ℕ) : ℤ) := by
    have hb := pd.brk
    rw [hlen_full, show w.ptr + ((seeded a).length + 6) + 1 = w.ptr + (seeded a).length + 7 by omega] at hb
    exact hb
  obtain ⟨st0, fr0, u0P, u0B⟩ := shrink_block (w := w) (m := m) (P := w.ptr) (l := (seeded a).length)
    above (by omega) pd.base pd.brkReg headFull brkFull
  let m₁ := evalBlock shrinkOps m
  have k0 : ∀ i, i ∉ ({10, 11, w.ptr, 257} : Finset ℕ) → m₁ i = m i := fr0
  have fullStored : Stored m (w.ptr + 1) (seeded a ++ p.handle a) :=
    fun i hi => pd.word i hi
  obtain ⟨seedM, handleM⟩ := stored_append.mp fullStored
  rw [show w.ptr + 1 + (seeded a).length = w.ptr + (seeded a).length + 1 by omega] at handleM
  have seed₁ : Stored m₁ (w.ptr + 1) (seeded a) :=
    stored_keep seedM (fun i lo up => k0 i (by simp; omega))
  have handle₁ : Stored m₁ (w.ptr + (seeded a).length + 1) (p.handle a) :=
    stored_keep handleM (fun i lo up => k0 i (by simp [Prices.handle] at up ⊢; omega))
  have pd₁ : PacketData w (seeded a) m₁ :=
    ⟨(k0 0 (by simp; omega)).trans pd.base,
     (k0 1 (by simp; omega)).trans pd.brkReg,
     (k0 2 (by simp; omega)).trans pd.top,
     u0B, by omega, u0P, fun i hi => seed₁ i hi⟩
  have stored₁ : Stored m₁ w.ptr (((seeded a).length : ℤ) :: seeded a) :=
    stored_cons.mpr ⟨pd₁.head, fun i hi => pd₁.word i hi⟩
  have sd := seededAt stored₁
  obtain ⟨q, sq⟩ : ∃ q, a.n * a.n = q := ⟨_, rfl⟩
  have count : m₁ (w.ptr + 1 + (q + q) + 5) = (grid a).length := by
    rw [show w.ptr + 1 + (q + q) + 5 = w.ptr + 2 * (a.n * a.n) + 6 by rw [sq]; omega]
    exact sd.count
  have init := sd.start
  rw [sq, show w.ptr + 2 * q + 7 + 2 * (grid a).length =
    w.ptr + 1 + (q + q) + 5 + 1 + (grid a).length + (grid a).length by omega] at init
  have wl := wordsV_length (initial a.B a.valid).val
  have width : ∀ z ∈ wordsV (initial a.B a.valid).val, bits z ≤ (w.env 0).width := fun z hz =>
    (incumbent_bits a _ le_rfl z hz).trans ((payload_fits_word a).trans
      (fitOld.2.trans (by simp [Window.env]; omega)))
  generalize wordsV (initial a.B a.valid).val = iw at init wl width ⊢
  have hl := seeded_length' a
  rw [sq] at hl
  obtain ⟨v, k, compute, ck, frame, v64⟩ := start_compute fitOld pd₁
  have keep (i : ℕ) (hi' : i < 3 ∨ 257 ≤ i) : v i = m₁ i :=
    frame i (by simp only [Finset.mem_Ico]; omega)
  have input : Stored v (w.ptr + 1 + (q + q) + 5 + 1 + (grid a).length + (grid a).length) iw :=
    stored_keep init (fun i lo _ => keep i (Or.inr (by omega)))
  obtain ⟨u, tail, tailFrame, saved, guard⟩ := start_tail6 (n := a.n) (iw := iw)
    sq (by omega) wl (by omega) (by omega) ((keep 0 (by omega)).trans pd₁.base)
    ((keep w.ptr (by omega)).trans pd₁.head) ((keep (w.ptr + 1) (by omega)).trans sd.dim)
    ((keep (w.ptr + 1 + (q + q) + 5) (by omega)).trans count) v64 input width
  have same₁₂ := (frame.mono Finset.subset_union_left).trans tailFrame
  have sameAll : SameOutside (footprint w) m u := by
    refine (fr0.mono ?_).trans (same₁₂.mono ?_)
    · intro i hi'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
      simp only [footprint, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    · intro i hi'
      simp only [Finset.mem_union, Finset.mem_Ico] at hi'
      simp only [footprint, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
  have reg (r : ℕ) (hr : r < 3) : u r = m₁ r :=
    same₁₂ r (by simp only [Finset.mem_union, Finset.mem_Ico]; omega)
  have stepsW : Steps w scalesStart m u _ := st0.seq (compute.seq tail)
  have bnds := Image.windowBounds p a
  refine ⟨u, _, liftSteps stepsW (hi.trans bnds.1) (wd.trans bnds.2), ?_, sameAll,
    ⟨(reg 0 (by omega)).trans pd₁.base, (reg 1 (by omega)).trans pd₁.brkReg,
      (reg 2 (by omega)).trans pd₁.top, ?_, ?_, ?_⟩, guard⟩
  · unfold estartCost; omega
  · refine stored_keep stored₁ fun i lo up => ?_
    simp only [List.length_cons] at up
    exact same₁₂ i (by simp only [Finset.mem_union, Finset.mem_Ico]; omega)
  · refine stored_keep handle₁ fun i lo up => ?_
    have h6 : (p.handle a).length = 6 := rfl
    rw [h6] at up
    exact same₁₂ i (by simp only [Finset.mem_union, Finset.mem_Ico]; omega)
  · have scaleAddress : scalePtr a w (grid a).length = w.ptr + 1 + (q + q) + 5 + 1 := by
      unfold scalePtr
      rw [Nat.sub_self, Nat.mul_assoc, sq]
      omega
    simpa only [savedWords, List.length_nil, List.append_nil, Nat.cast_zero, scaleAddress] using saved

/-! ## `scaleNext` path -/

private theorem next_block6 {w : Window} {m : Memory} {P l rem sp : ℕ} (above : 257 < P)
    (room : P + l + 7 + 6 ≤ w.hi) (pos : 0 < rem) (remHi : rem ≤ w.hi) (spHi : sp + 2 ≤ w.hi)
    (base : m 0 = P) (head : m P = l)
    (s1 : m (P + l + 7 + 1) = rem) (s2 : m (P + l + 7 + 2) = sp) :
    let u := evalBlock nextOps6 m
    Steps w (Layered.block nextOps6) m u 18 ∧
      SameOutside ({4, 9, 10, 11, 12, 13, 14, 15, 21, 22,
        P + l + 7 + 1, P + l + 7 + 2, P + l + 7 + 3} : Finset ℕ) m u ∧
      u (P + l + 7 + 1) = ((rem - 1 : ℕ) : ℤ) ∧
      u (P + l + 7 + 2) = ((sp + 2 : ℕ) : ℤ) ∧
      u (P + l + 7 + 3) = 0 ∧ u 4 = ((rem - 1 : ℕ) : ℤ) := by
  let tr : List Words.Instruction :=
    [.lit 10 1, .lit 9 7, .load 11 0 P l, .add 12 0 11 P l, .add 12 12 9 (P + l) 7,
     .add 13 12 10 (P + l + 7) 1, .load 14 13 (P + l + 7 + 1) rem, .sub 14 14 10 rem 1,
     .store 13 14 (P + l + 7 + 1) (rem - 1),
     .add 13 13 10 (P + l + 7 + 1) 1, .load 15 13 (P + l + 7 + 2) sp,
     .lit 21 2, .add 15 15 21 sp 2, .store 13 15 (P + l + 7 + 2) (sp + 2),
     .add 13 13 10 (P + l + 7 + 2) 1, .lit 22 0, .store 13 22 (P + l + 7 + 3) 0,
     .add 4 14 22 (rem - 1) 0]
  have ok : Words.valid w ({4, 9, 10, 11, 12, 13, 14, 15, 21, 22,
      P + l + 7 + 1, P + l + 7 + 2, P + l + 7 + 3} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, base, head, s1, s2] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock nextOps6 m = _ at e
  refine ⟨Steps.block nextOps6 safe, evalBlock_frame fr, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [e]
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
       Finsupp.update_apply] <;> trace_valid

theorem enext_path {p : Prices} {a : Input} {w c : Window}
    (hi : w.hi ≤ (rootWindow a).hi) (wd : w.width ≤ (rootWindow a).width)
    (fit : sized w a (treeDepth a.n + 20) (seeded a))
    (rem : ℕ) (bw log : List ℤ) (m : Memory) (pos : 0 < rem) (le : rem ≤ (grid a).length)
    (fits : (enumSaved p a w c rem bw log).length + 1 ≤ page a.n a.S)
    (home : EHome p a w c rem bw log m) :
    ∃ u j, Steps (p.window a) scaleNext m u j ∧ j ≤ 18 ∧ SameOutside (footprint w) m u ∧
      EHome p a w c (rem - 1) bw [] u ∧ u 4 = ((rem - 1 : ℕ) : ℤ) := by
  have above := w.above
  have len := seeded_length a
  have room : w.ptr + (seeded a).length + 1 + (treeDepth a.n + 20) * page a.n a.S ≤ w.hi := fit.1
  have pageLe : page a.n a.S ≤ (treeDepth a.n + 20) * page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [enumSaved_length] at fits
  obtain ⟨s0, s1, s2, _, s4, sb, _⟩ := saved_iff.mp home.saved
  have head : m w.ptr = ((seeded a).length : ℤ) := (stored_cons.mp home.parent).1
  have spv : scalePtr a w rem = w.ptr + 2 * a.n * a.n + 7 + 2 * ((grid a).length - rem) := rfl
  have spn : scalePtr a w (rem - 1) = scalePtr a w rem + 2 := by unfold scalePtr; omega
  obtain ⟨steps, same, v1, v2, v3, v4⟩ := next_block6 (w := w) (m := m) (P := w.ptr)
    (l := (seeded a).length) (rem := rem) (sp := scalePtr a w rem)
    above (by omega) pos (by omega) (by omega) home.base head s1 s2
  have keep : ∀ i, (i < 258 → i ∉ ({4, 9, 10, 11, 12, 13, 14, 15, 21, 22} : Finset ℕ)) →
      (i < w.ptr + (seeded a).length + 7 + 1 ∨ w.ptr + (seeded a).length + 7 + 3 < i) →
      evalBlock nextOps6 m i = m i := by
    intro i reg cell
    apply same
    simp only [Finset.mem_insert, Finset.mem_singleton] at reg ⊢
    omega
  have bnds := Image.windowBounds p a
  refine ⟨_, _, liftSteps steps (hi.trans bnds.1) (wd.trans bnds.2), le_rfl, same.mono ?_, ?_, v4⟩
  · intro i hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    simp only [footprint, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  · refine ⟨(keep 0 (by simp) (by omega)).trans home.base,
      (keep 1 (by simp) (by omega)).trans home.brk,
      (keep 2 (by simp) (by omega)).trans home.top,
      stored_keep home.parent (fun i lo up => keep i (by intro; omega) (by simp at up; omega)),
      stored_keep home.handle (fun i lo up => keep i (by intro; omega)
        (by simp [Prices.handle] at up; omega)),
      saved_iff.mpr ⟨(keep _ (by intro; omega) (by omega)).trans s0, v1, ?_, v3,
        (keep _ (by intro; omega) (by omega)).trans s4,
        stored_keep sb (fun i lo up => keep i (by intro; omega) (by omega)), stored_nil _ _⟩⟩
    rw [v2, spn]

/-! ## `scalesEnd` path -/

theorem efinish_path {p : Prices} {a : Input} {w c : Window}
    (hi : w.hi ≤ (rootWindow a).hi)
    (fit : sized w a (treeDepth a.n + 20) (seeded a ++ p.handle a))
    (bw log : List ℤ) (m : Memory) (home : EHome p a w c 0 bw log m) :
    ∃ u j, Steps (p.window a) scalesEnd m u j ∧ j ≤ 65 ∧ SameOutside (footprint w) m u ∧
      PacketData w (p.handle a) u := by
  have h1 := fit.1
  simp only [List.length_append, Prices.handle, List.length_cons, List.length_nil] at h1
  obtain ⟨u, steps, same, pk⟩ := Amplify.returnHandle_path (p := p) (a := a) (w := w) (m := m)
    (parent := seeded a) (rewind := 0) hi home.base home.brk home.top
    (stored_cons.mp home.parent).1 (Nat.zero_le _) (Nat.zero_le _) (by omega)
    (by simp; omega) (by simpa using home.handle)
  exact ⟨u, 65, steps, le_rfl, same, pk⟩

end LinftySVP.Layered.Enumeration.Impl.Basic
