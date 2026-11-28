import LinftySVP.Layered.Enumeration.Impl.Basic.StartParts
import LinftySVP.Layered.Impl.Basic.Receive

/-! Deterministic marshalling and read-back paths on `p.window a` for the six
legacy search sites and `.terminal`. Running directly on `p.window a` covers the
word width of `p.handle a` via `Prices.handle_bits_zero`, while `SameOutside (footprint w)`
preserves both `journalRep` and any outer separating frame. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Basic

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model
open Main.Impl.Kit Main.Impl.Basic Main.Impl.Merge
open Main.Impl.Leaf.Copy (Stored)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

local macro "trace_valid" : tactic => `(tactic|
  ((repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip))

/-! ## Global word-width bound for payload words -/

theorem payload_le_global_width (p : Prices) (a : Input) :
    payloadBits a ≤ ((p.window a).env 0).width :=
  (payload_fits_word a).trans (by simp [Window.env, Prices.window]; omega)

/-! ## Marshalling (`prepCode6`) on `p.window a` -/

def prepRegs6 : Finset ℕ :=
  {7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37}

private theorem block_a6 {W : Window} {m : Memory} {P l cp : ℕ} (above : 257 < P)
    (lo : P + l + 7 < cp) (room : cp + 1 ≤ W.hi)
    (base : m 0 = P) (head : m P = l) (child : m (P + l + 7) = cp) :
    let u := evalBlock headA6 m
    Steps W (Layered.block headA6) m u 9 ∧
      SameOutside ({7, 8, 10, 11, 12, 13, 36, 37} : Finset ℕ) m u ∧
      u 7 = cp ∧ u 8 = 0 ∧ u 10 = 1 ∧ u 12 = (P + l + 7 : ℕ) ∧ u 13 = (cp + 1 : ℕ) ∧
      u 36 = (P + l + 1 : ℕ) ∧ u 37 = 6 := by
  let tr : List Words.Instruction :=
    [.lit 10 1, .lit 37 6, .load 11 0 P l, .add 36 0 11 P l, .add 36 36 10 (P + l) 1,
     .add 12 36 37 (P + l + 1) 6, .load 7 12 (P + l + 7) cp, .lit 8 0, .add 13 7 10 cp 1]
  have ok : Words.valid W ({7, 8, 10, 11, 12, 13, 36, 37} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, base, head, child] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
  change evalBlock headA6 m = _ at e
  refine ⟨Steps.block headA6 safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
     Finsupp.update_apply] <;> trace_valid

private theorem block_b6 {W : Window} {m : Memory} {P n q : ℕ} (sq : n * n = q) (above : 257 < P)
    (room : P + 2 + 2 * q ≤ W.hi) (base : m 0 = P) (one : m 10 = 1) (dim : m (P + 1) = n) :
    let u := evalBlock headB m
    Steps W (Layered.block headB) m u 5 ∧ SameOutside ({21, 22, 23, 24} : Finset ℕ) m u ∧
      u 21 = (P + 1 : ℕ) ∧ u 22 = n ∧ u 23 = (q + q : ℕ) ∧ u 24 = (q + q + 1 : ℕ) := by
  have nq : n ≤ q := by rw [← sq]; exact Nat.le_mul_self n
  let tr : List Words.Instruction :=
    [.add 21 0 10 P 1, .load 22 21 (P + 1) n, .mul 23 22 22 n n, .add 23 23 23 q q,
     .add 24 23 10 (q + q) 1]
  have ok : Words.valid W ({21, 22, 23, 24} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, base, one, dim, sq] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
  change evalBlock headB m = _ at e
  refine ⟨Steps.block headB safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
     Finsupp.update_apply, sq]

private theorem block_c6 {W : Window} {m : Memory} {sv sp ll : ℕ} (above : 257 < sv)
    (room : sv + 4 ≤ W.hi) (spHi : sp ≤ W.hi) (llHi : ll ≤ W.hi) (spill : m 12 = sv)
    (s2 : m (sv + 2) = sp) (s3 : m (sv + 3) = ll) :
    let u := evalBlock headC m
    Steps W (Layered.block headC) m u 6 ∧ SameOutside ({14, 15, 25, 26} : Finset ℕ) m u ∧
      u 14 = 2 ∧ u 25 = sp ∧ u 26 = ll := by
  let tr : List Words.Instruction :=
    [.lit 14 2, .add 25 12 14 sv 2, .load 25 25 (sv + 2) sp, .lit 15 3, .add 26 12 15 sv 3,
     .load 26 26 (sv + 3) ll]
  have ok : Words.valid W ({14, 15, 25, 26} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, spill, s2, s3] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
  change evalBlock headC m = _ at e
  refine ⟨Steps.block headC safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
     Finsupp.update_apply]

private theorem block_d6 {W : Window} {m : Memory} {P sv n q : ℕ} (above : 257 < P)
    (room : sv + 5 + (n + n) + (q + q + n + 6) ≤ W.hi) (low : P + 1 + (q + q + 1) ≤ W.hi)
    (spill : m 12 = sv) (dim : m 22 = n) (bas : m 21 = (P + 1 : ℕ))
    (cnt : m 24 = (q + q + 1 : ℕ)) (sq : m 23 = (q + q : ℕ)) :
    let u := evalBlock headD m
    Steps W (Layered.block headD) m u 11 ∧
      SameOutside ({15, 27, 28, 29, 30, 31, 32, 33} : Finset ℕ) m u ∧
      u 27 = (sv + 5 + (n + n) : ℕ) ∧ u 28 = (sv + 4 : ℕ) ∧ u 29 = (P + 1 + (q + q + 1) : ℕ) ∧
      u 30 = (q + q + n + 6 : ℕ) ∧ u 31 = (sv + 5 + (n + n) + (q + q + n + 6) : ℕ) ∧
      u 32 = (n + n : ℕ) ∧ u 33 = (sv + 5 : ℕ) := by
  let tr : List Words.Instruction :=
    [.lit 15 5, .add 33 12 15 sv 5, .add 32 22 22 n n, .add 27 33 32 (sv + 5) (n + n),
     .lit 15 4, .add 28 12 15 sv 4, .add 29 21 24 (P + 1) (q + q + 1), .lit 15 6,
     .add 30 23 22 (q + q) n, .add 30 30 15 (q + q + n) 6,
     .add 31 27 30 (sv + 5 + (n + n)) (q + q + n + 6)]
  have ok : Words.valid W ({15, 27, 28, 29, 30, 31, 32, 33} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, spill, dim, bas, cnt, sq] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
  change evalBlock headD m = _ at e
  refine ⟨Steps.block headD safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
     Finsupp.update_apply]

structure EHeadOut (u : Memory) (P sv sv' n q sp ll cp : ℕ) : Prop where
  r7 : u 7 = cp
  r8 : u 8 = 0
  r10 : u 10 = 1
  r13 : u 13 = (cp + 1 : ℕ)
  r14 : u 14 = 2
  r21 : u 21 = (P + 1 : ℕ)
  r24 : u 24 = (2 * q + 1 : ℕ)
  r25 : u 25 = sp
  r26 : u 26 = ll
  r27 : u 27 = (sv' + 5 + 2 * n : ℕ)
  r28 : u 28 = (sv' + 4 : ℕ)
  r29 : u 29 = (P + 2 * q + 2 : ℕ)
  r30 : u 30 = (6 + n + 2 * q : ℕ)
  r31 : u 31 = (sv' + 5 + 2 * n + (6 + n + 2 * q) : ℕ)
  r32 : u 32 = (2 * n : ℕ)
  r33 : u 33 = (sv' + 5 : ℕ)
  r36 : u 36 = sv
  r37 : u 37 = 6

private theorem head_path6 {W : Window} {m : Memory} {P l n q sp ll cp : ℕ} (sq : n * n = q)
    (above : 257 < P) (lo : P + l + 7 + 5 + 2 * n + (6 + n + 2 * q) < cp) (room : cp + 1 ≤ W.hi)
    (basis : 2 + 2 * q ≤ l) (spHi : sp ≤ W.hi) (llHi : ll ≤ W.hi)
    (base : m 0 = P) (head : m P = l) (dim : m (P + 1) = n) (child : m (P + l + 7) = cp)
    (s2 : m (P + l + 7 + 2) = sp) (s3 : m (P + l + 7 + 3) = ll) :
    ∃ u, Steps W prepHead6 m u 31 ∧ SameOutside prepRegs6 m u ∧
      EHeadOut u P (P + l + 1) (P + l + 7) n q sp ll cp := by
  obtain ⟨sa, fa, a7, a8, a10, a12, a13, a36, a37⟩ :=
    block_a6 (W := W) (m := m) above (by omega) room base head child
  set ma := evalBlock headA6 m
  have ka : ∀ i, i ∉ ({7, 8, 10, 11, 12, 13, 36, 37} : Finset ℕ) → ma i = m i := fa
  obtain ⟨sb, fb, b21, b22, b23, b24⟩ := block_b6 (W := W) (m := ma) sq above (by omega)
    ((ka 0 (by decide)).trans base) a10 ((ka _ (by simp; omega)).trans dim)
  set mb := evalBlock headB ma
  have kb : ∀ i, i ∉ ({21, 22, 23, 24} : Finset ℕ) → mb i = ma i := fb
  obtain ⟨sc, fc, c14, c25, c26⟩ := block_c6 (W := W) (m := mb) (sv := P + l + 7)
    (by omega) (by omega) spHi llHi ((kb 12 (by decide)).trans a12)
    ((kb _ (by simp; omega)).trans ((ka _ (by simp; omega)).trans s2))
    ((kb _ (by simp; omega)).trans ((ka _ (by simp; omega)).trans s3))
  set mc := evalBlock headC mb
  have kc : ∀ i, i ∉ ({14, 15, 25, 26} : Finset ℕ) → mc i = mb i := fc
  obtain ⟨sd, fd, d27, d28, d29, d30, d31, d32, d33⟩ :=
    block_d6 (W := W) (m := mc) (P := P) (sv := P + l + 7) (n := n) (q := q)
      above (by omega) (by omega) ((kc 12 (by decide)).trans ((kb 12 (by decide)).trans a12))
      ((kc 22 (by decide)).trans b22) ((kc 21 (by decide)).trans b21)
      ((kc 24 (by decide)).trans b24) ((kc 23 (by decide)).trans b23)
  set md := evalBlock headD mc
  have kd : ∀ i, i ∉ ({15, 27, 28, 29, 30, 31, 32, 33} : Finset ℕ) → md i = mc i := fd
  refine ⟨md, sa.seq (sb.seq (sc.seq sd)), ?_, ?_⟩
  · refine (fa.mono ?_).trans ((fb.mono ?_).trans ((fc.mono ?_).trans (fd.mono ?_))) <;> decide
  have back : ∀ i r, i ∉ ({15, 27, 28, 29, 30, 31, 32, 33} : Finset ℕ) →
      i ∉ ({14, 15, 25, 26} : Finset ℕ) → i ∉ ({21, 22, 23, 24} : Finset ℕ) →
      ma i = r → md i = r := fun i r h1 h2 h3 h =>
    (kd i h1).trans ((kc i h2).trans ((kb i h3).trans h))
  exact ⟨back 7 _ (by decide) (by decide) (by decide) a7,
    back 8 _ (by decide) (by decide) (by decide) a8,
    back 10 _ (by decide) (by decide) (by decide) a10,
    back 13 _ (by decide) (by decide) (by decide) a13,
    (kd 14 (by decide)).trans c14,
    (kd 21 (by decide)).trans ((kc 21 (by decide)).trans b21),
    (kd 24 (by decide)).trans ((kc 24 (by decide)).trans (b24.trans (by push_cast; ring))),
    (kd 25 (by decide)).trans c25,
    (kd 26 (by decide)).trans c26,
    d27.trans (by push_cast; ring), d28,
    d29.trans (by push_cast; ring), d30.trans (by push_cast; ring),
    d31.trans (by push_cast; ring), d32.trans (by push_cast; ring), d33,
    back 36 _ (by decide) (by decide) (by decide) a36,
    back 37 _ (by decide) (by decide) (by decide) a37⟩

theorem ESrc.free (x : ESrc) : Free x.regs.1 ∧ Free x.regs.2 := by
  cases x <;> simp [ESrc.regs, Free]

def ESrc.words (p : Prices) (a : Input) (rem : ℕ) (bw log : List ℤ) : ESrc → List ℤ
  | .basis => wordsB a.B
  | .scale => wordsQ (scaleOf a rem)
  | .log => log
  | .zero => [0]
  | .depth => [(treeDepth a.n : ℤ)]
  | .grid => log.take (gridLen a.n)
  | .offset => (log.drop (gridLen a.n)).take (2 * a.n)
  | .best => bw
  | .handle => p.handle a

def ESrc.addr (P sv sv' n sp : ℕ) : ESrc → ℕ
  | .basis => P + 1
  | .scale => sp
  | .log | .grid => sv' + 5 + 2 * n
  | .zero => sv' + 4
  | .depth => P + 2 * (n * n) + 2
  | .offset => sv' + 5 + 2 * n + gridLen n
  | .best => sv' + 5
  | .handle => sv

def ESrc.fine (a : Input) (log : List ℤ) : ESrc → Prop
  | .grid => gridLen a.n ≤ log.length
  | .offset => gridLen a.n + 2 * a.n ≤ log.length
  | _ => True

def ESrc.seg (p : Prices) (a : Input) (rem : ℕ) (bw log : List ℤ) (P sv sv' sp : ℕ) (x : ESrc) : Seg :=
  ⟨x.regs.1, x.regs.2, x.addr P sv sv' a.n sp, x.words p a rem bw log⟩

private theorem esrc_stored {p : Prices} {a : Input} {w c : Window} {rem : ℕ}
    {bw log : List ℤ} {m : Memory} (pos : 0 < rem) (le : rem ≤ (grid a).length)
    (bwLen : bw.length = 2 * a.n) (home : EHome p a w c rem bw log m) (x : ESrc) :
    Stored m (x.addr w.ptr (w.ptr + (seeded a).length + 1) (w.ptr + (seeded a).length + 7)
      a.n (scalePtr a w rem)) (x.words p a rem bw log) := by
  have sd := seededAt home.parent
  obtain ⟨_, _, _, _, s4, sb, sl⟩ := saved_iff.mp home.saved
  rw [bwLen] at sl
  cases x
  · exact sd.basis
  · exact sd.scale pos le
  · exact sl
  · exact stored_cons.mpr ⟨s4, stored_nil _ _⟩
  · exact stored_cons.mpr ⟨sd.depth, stored_nil _ _⟩
  · exact stored_take sl _
  · exact stored_take (stored_drop sl _) _
  · exact sb
  · exact home.handle

private theorem esrc_ready {p : Prices} {a : Input} {W : Window} {rem : ℕ}
    {bw log : List ℤ} {m u : Memory} {P sv sv' q sp cp : ℕ}
    (sq : a.n * a.n = q) (x : ESrc) (fx : x.fine a log)
    (out : EHeadOut u P sv sv' a.n q sp log.length cp) (bwLen : bw.length = 2 * a.n)
    (above : 257 < P) (psv : P < sv) (svEq : sv + 6 = sv') (psp : P ≤ sp)
    (b1 : P + 2 + 2 * q ≤ cp) (b2 : sp + 2 ≤ cp) (b3 : sv' + 5 + 2 * a.n + log.length ≤ cp)
    (stored : Stored m (x.addr P sv sv' a.n sp) (x.words p a rem bw log))
    (keep : ∀ i, 257 < i → u i = m i)
    (width : ∀ z ∈ x.words p a rem bw log, bits z ≤ (W.env 0).width) :
    (ESrc.seg p a rem bw log P sv sv' sp x).Ready W u (cp + 1) := by
  have wl : (wordsB a.B).length = 1 + 2 * q := by rw [wordsB_length, Nat.mul_assoc, sq]
  have h6 : (p.handle a).length = 6 := rfl
  have lo : 257 < x.addr P sv sv' a.n sp := by cases x <;> simp only [ESrc.addr] <;> omega
  refine ⟨x.free.1, x.free.2, lo, ?_, ?_, ?_,
    stored_keep stored (fun i l _ => keep i (by change x.addr P sv sv' a.n sp ≤ i at l; omega)), width⟩
  · cases x <;> simp only [ESrc.seg, ESrc.addr, ESrc.words, ESrc.fine, gridLen, wl, sq, h6,
      List.length_take, List.length_drop, List.length_cons, List.length_nil, wordsQ, bwLen] at fx ⊢ <;> omega
  · cases x
    · exact out.r21
    · exact out.r25
    · exact out.r27
    · exact out.r28
    · exact out.r29.trans (by rw [← sq]; rfl)
    · exact out.r27
    · exact out.r31.trans (by
        change _ = ((sv' + 5 + 2 * a.n + gridLen a.n : ℕ) : ℤ)
        rw [gridLen, Nat.mul_assoc, sq])
    · exact out.r33
    · exact out.r36
  · cases x
    · change u 24 = (((wordsB a.B).length : ℕ) : ℤ)
      rw [out.r24, wl]; push_cast; ring
    · change u 14 = (((wordsQ (scaleOf a rem)).length : ℕ) : ℤ)
      rw [out.r14]; rfl
    · exact out.r26
    · change u 10 = (([(0 : ℤ)].length : ℕ) : ℤ); rw [out.r10]; rfl
    · change u 10 = (([(treeDepth a.n : ℤ)].length : ℕ) : ℤ); rw [out.r10]; rfl
    · change u 30 = (((log.take (gridLen a.n)).length : ℕ) : ℤ)
      simp only [ESrc.fine] at fx
      rw [out.r30, List.length_take, min_eq_left fx, gridLen, Nat.mul_assoc, sq]
    · change u 32 = ((((log.drop (gridLen a.n)).take (2 * a.n)).length : ℕ) : ℤ)
      simp only [ESrc.fine] at fx
      rw [out.r32, List.length_take, List.length_drop, min_eq_left (by omega)]
    · change u 32 = ((bw.length : ℕ) : ℤ); rw [out.r32, bwLen]
    · change u 37 = (((p.handle a).length : ℕ) : ℤ); rw [out.r37, h6]; rfl

theorem eprep_path {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi)
    (fit : sized w a (treeDepth a.n + 20) (seeded a))
    (xs : List ESrc) {rem : ℕ} {bw log : List ℤ} {m : Memory}
    (pos : 0 < rem) (le : rem ≤ (grid a).length) (bwLen : bw.length = 2 * a.n)
    (fine : ∀ x ∈ xs, x.fine a log) (cap : log.length ≤ logCap a)
    (words : ∀ z ∈ xs.flatMap (ESrc.words p a rem bw log), bits z ≤ ((p.window a).env 0).width)
    (room : (kid a w).ptr + (xs.flatMap (ESrc.words p a rem bw log)).length + 1 ≤ w.hi)
    (home : EHome p a w (kid a w) rem bw log m) :
    ∃ u, Steps (p.window a) (prepCode6 xs) m u
        (37 + 8 * (xs.flatMap (ESrc.words p a rem bw log)).length + 8 * xs.length) ∧
      SameOutside (footprint w) m u ∧
      Staged w (kid a w) (seeded a) (enumSaved p a w (kid a w) rem bw log)
        (xs.flatMap (ESrc.words p a rem bw log)) u := by
  let W := p.window a
  have hiW : w.hi ≤ W.hi := hi.trans (Image.windowBounds p a).1
  have above := w.above
  have geo := kid_geometry a w
  have hl := seeded_length' a
  have pr := enumPage_room a
  have big : w.ptr + (seeded a).length + 1 + (treeDepth a.n + 20) * page a.n a.S ≤ w.hi := fit.1
  have pageLe : page a.n a.S ≤ (treeDepth a.n + 20) * page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨q, sq⟩ : ∃ q, a.n * a.n = q := ⟨_, rfl⟩
  have lc : logCap a = 8 + 3 * a.n + 2 * q + 4 * (a.n * Lcap a.n) := by unfold logCap; rw [sq]
  rw [sq] at hl
  have cpv : (kid a w).ptr = w.ptr + (seeded a).length + 1 + page a.n a.S := geo.ptr
  have spv : scalePtr a w rem = w.ptr + 2 * q + 7 + 2 * ((grid a).length - rem) := by
    unfold scalePtr; rw [Nat.mul_assoc, sq]
  obtain ⟨s0, _, s2, s3, _, _, _⟩ := saved_iff.mp home.saved
  have sd := seededAt home.parent
  set ys := xs.flatMap (ESrc.words p a rem bw log) with hys
  obtain ⟨u1, st1, fr1, out⟩ := head_path6 (W := W) (m := m) (P := w.ptr) (l := (seeded a).length)
    (n := a.n) (q := q) (sp := scalePtr a w rem) (ll := log.length) (cp := (kid a w).ptr)
    sq above (by omega) (by omega) (by omega) (by omega) (by omega)
    home.base sd.head sd.dim s0 s2 s3
  have keep1 : ∀ i, 257 < i → u1 i = m i := fun i hi' => fr1 i (by simp [prepRegs6]; omega)
  have reg1 : ∀ r, r ≤ 6 → u1 r = m r := fun r hr => fr1 r (by simp [prepRegs6]; omega)
  let segs := xs.map (ESrc.seg p a rem bw log w.ptr (w.ptr + (seeded a).length + 1)
    (w.ptr + (seeded a).length + 7) (scalePtr a w rem))
  have flat : segs.flatMap Seg.words = ys := by simp only [segs, hys, List.flatMap_map]; rfl
  have regsEq : segs.map Seg.regs = xs.map ESrc.regs := by simp only [segs, List.map_map]; rfl
  have ready : ∀ y ∈ segs, y.Ready W u1 ((kid a w).ptr + 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact esrc_ready sq x (fine x hx) out bwLen above (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (esrc_stored pos le bwLen home x) keep1
      (fun z hz => words z (List.mem_flatMap.mpr ⟨x, hx, hz⟩))
  obtain ⟨u2, st2, fr2, stored2, cur2⟩ := emit_path (w := W) segs u1 ((kid a w).ptr + 1)
    ready out.r8 out.r13 (by omega) (by rw [flat]; omega)
  rw [flat] at st2 fr2 stored2 cur2
  rw [regsEq, List.length_map] at st2
  have reg2 : ∀ r, r ≤ 12 → u2 r = u1 r := fun r hr =>
    fr2 r (emitWrites_low (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))
  have cell2 : ∀ i, 257 < i → i < (kid a w).ptr + 1 → u2 i = u1 i := fun i lo hi' =>
    fr2 i (emitWrites_cell lo (Or.inl hi'))
  obtain ⟨st3, fr3, t0, t1, t2⟩ := tail_block (w := W) (m := u2) (P := w.ptr) (cp := (kid a w).ptr)
    (t := ys.length) above (by omega) (by omega)
    ((reg2 0 (by omega)).trans ((reg1 0 (by omega)).trans home.base))
    ((reg2 1 (by omega)).trans ((reg1 1 (by omega)).trans home.brk))
    ((reg2 7 (by omega)).trans out.r7) ((reg2 10 (by omega)).trans out.r10) cur2
  set u3 := evalBlock prepTail u2
  have keep3 : ∀ i, i ∉ ({34, 35, (kid a w).ptr, 257, (kid a w).ptr - 1} : Finset ℕ) → u3 i = u2 i := fr3
  have back : ∀ i, w.ptr ≤ i → i < (kid a w).ptr - 1 → u3 i = m i := fun i lo hi' =>
    (keep3 i (by simp; omega)).trans ((cell2 i (by omega) (by omega)).trans (keep1 i (by omega)))
  have regs : ∀ r, r ≤ 6 → u3 r = m r := fun r hr =>
    (keep3 r (by simp; omega)).trans ((reg2 r (by omega)).trans (reg1 r hr))
  refine ⟨u3, ?_, ?_, ⟨(regs 0 (by omega)).trans home.base, ?_, ?_, ?_, ?_, ?_, t2⟩⟩
  · have h := st1.seq (st2.seq st3)
    rwa [show 31 + (8 * ys.length + 8 * xs.length + 6) = 37 + 8 * ys.length + 8 * xs.length by omega] at h
  · refine (fr1.mono ?_).trans ((fr2.mono ?_).trans (fr3.mono ?_)) <;> intro i hi' <;>
    simp only [prepRegs6, emitWrites, Main.Impl.Leaf.Copy.writes, Main.Impl.Leaf.Copy.bankWrites,
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hi' <;>
    simp only [footprint, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] <;> omega
  · exact (keep3 7 (by simp; omega)).trans ((reg2 7 (by omega)).trans out.r7)
  · exact (keep3 8 (by simp; omega)).trans ((reg2 8 (by omega)).trans out.r8)
  · have upd : ∀ i, i ≠ 0 → (u3.update 0 ((kid a w).ptr : ℤ)) i = u3 i := fun i hi' => by
      rw [Finsupp.update_apply]; split_ifs with h; exact (hi' h).elim; rfl
    refine ⟨by rw [Finsupp.update_apply]; split_ifs with h; rfl; exact (h rfl).elim,
      ?_, ?_, ?_, by rw [geo.top]; omega, ?_, ?_⟩
    · rw [upd 1 (by omega)]; exact (regs 1 (by omega)).trans home.brk
    · rw [upd 2 (by omega), geo.top]; exact (regs 2 (by omega)).trans home.top
    · rw [upd 257 (by omega), t1]; push_cast; ring
    · rw [upd _ (by omega), t0]
    · intro i hi'
      rw [upd _ (by omega), keep3 _ (by simp; omega)]
      exact stored2 i hi'
  · exact stored_keep home.parent (fun i lo hi' => back i lo (by simp at hi'; omega))
  · exact stored_keep home.fullSaved (fun i lo hi' => back i (by omega) (by
      have hf := enumFits_of_cap p w (kid a w) rem bwLen cap
      omega))

def epayCap (a : Input) : ℕ := payCap a + 6
def eprepCost (a : Input) : ℕ := 69 + 8 * epayCap a

theorem searchSrcs_payload (p : Prices) (a : Input) {k : SearchSite} (hk : k ≠ .reportBudget)
    (rem : ℕ) (bw log : List ℤ) :
    sitePayload a k.original (wordsQ (scaleOf a rem)) log bw =
      (searchSrcs k).flatMap (ESrc.words p a rem bw log) := by
  cases k <;> first | exact absurd rfl hk | simp [sitePayload, searchSrcs, ESrc.words, SearchSite.original, List.append_assoc]

theorem terminalSrcs_payload (p : Prices) (a : Input) (rem : ℕ) (bw log : List ℤ) :
    wordsB a.B ++ log ++ bw ++ p.handle a =
      terminalSrcs.flatMap (ESrc.words p a rem bw log) := by
  simp [terminalSrcs, ESrc.words, List.append_assoc]

theorem searchSrcs_fine {a : Input} {k : SearchSite} (hk : k ≠ .reportBudget) {log : List ℤ}
    (shape : LogShape a k.original log) : ∀ x ∈ searchSrcs k, x.fine a log := by
  intro x hx
  cases x <;> simp only [ESrc.fine] <;> try trivial
  all_goals cases k <;> first | exact absurd rfl hk |
    (simp [searchSrcs] at hx; try (simp only [LogShape, SearchSite.original] at shape; omega))

theorem searchPrepare_path {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi) (fit : sized w a (treeDepth a.n + 20) (seeded a))
    {k : SearchSite} (hk : k ≠ .reportBudget) {rem : ℕ} {bw log : List ℤ} {m : Memory}
    (pos : 0 < rem) (le : rem ≤ (grid a).length) (bwLen : bw.length = 2 * a.n)
    (shape : LogShape a k.original log) (cap : log.length ≤ logCap a)
    (words : ∀ z ∈ sitePayload a k.original (wordsQ (scaleOf a rem)) log bw, bits z ≤ payloadBits a)
    (room : (kid a w).ptr + (sitePayload a k.original (wordsQ (scaleOf a rem)) log bw).length + 1 ≤ w.hi)
    (home : EHome p a w (kid a w) rem bw log m) :
    ∃ u j, Steps (p.window a) (searchPrepare k) m u j ∧ j ≤ eprepCost a ∧
      SameOutside (footprint w) m u ∧
      Staged w (kid a w) (seeded a) (enumSaved p a w (kid a w) rem bw log)
        (sitePayload a k.original (wordsQ (scaleOf a rem)) log bw) u := by
  have wordsW : ∀ z ∈ (searchSrcs k).flatMap (ESrc.words p a rem bw log),
      bits z ≤ ((p.window a).env 0).width := by
    rw [← searchSrcs_payload p a hk rem bw log]
    intro z hz; exact (words z hz).trans (payload_le_global_width p a)
  rw [searchSrcs_payload p a hk rem bw log] at room ⊢
  obtain ⟨u, st, same, staged⟩ := eprep_path (p := p) (a := a) (w := w) (rem := rem)
    (bw := bw) (log := log) (m := m) hi fit (searchSrcs k) pos le bwLen
    (searchSrcs_fine hk shape) cap wordsW room home
  have hlen : ((searchSrcs k).flatMap (ESrc.words p a rem bw log)).length ≤ epayCap a := by
    have wl : (wordsB a.B).length = 1 + 2 * (a.n * a.n) := by rw [wordsB_length, Nat.mul_assoc]
    have gl : gridLen a.n = 6 + a.n + 2 * (a.n * a.n) := by rw [gridLen, Nat.mul_assoc]
    unfold epayCap payCap
    rw [gl] at *
    cases k <;> simp [searchSrcs, ESrc.words, wl, wordsQ, bwLen, gl] <;> omega
  have hsl : (searchSrcs k).length ≤ 4 := by cases k <;> simp [searchSrcs]
  exact ⟨u, _, st, by unfold eprepCost; omega, same, staged⟩

theorem prepareTerminal_path {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi) (fit : sized w a (treeDepth a.n + 20) (seeded a))
    {rem : ℕ} {bw log : List ℤ} {m : Memory}
    (pos : 0 < rem) (le : rem ≤ (grid a).length) (bwLen : bw.length = 2 * a.n)
    (cap : log.length ≤ logCap a)
    (words : ∀ z ∈ wordsB a.B ++ log ++ bw, bits z ≤ payloadBits a)
    (room : (kid a w).ptr + (wordsB a.B ++ log ++ bw ++ p.handle a).length + 1 ≤ w.hi)
    (home : EHome p a w (kid a w) rem bw log m) :
    ∃ u j, Steps (p.window a) prepareTerminal m u j ∧ j ≤ eprepCost a ∧
      SameOutside (footprint w) m u ∧
      Staged w (kid a w) (seeded a) (enumSaved p a w (kid a w) rem bw log)
        (wordsB a.B ++ log ++ bw ++ p.handle a) u := by
  have wordsW : ∀ z ∈ terminalSrcs.flatMap (ESrc.words p a rem bw log),
      bits z ≤ ((p.window a).env 0).width := by
    rw [← terminalSrcs_payload p a rem bw log]
    intro z hz
    rcases List.mem_append.mp hz with hpre | hhand
    · exact (words z hpre).trans (payload_le_global_width p a)
    · exact p.handle_bits_zero a hhand
  rw [terminalSrcs_payload p a rem bw log] at room ⊢
  have hfine : ∀ x ∈ terminalSrcs, x.fine a log := by
    intro x hx
    simp only [terminalSrcs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> trivial
  obtain ⟨u, st, same, staged⟩ := eprep_path (p := p) (a := a) (w := w) (rem := rem)
    (bw := bw) (log := log) (m := m) hi fit terminalSrcs pos le bwLen
    hfine cap wordsW room home
  have hlen : (terminalSrcs.flatMap (ESrc.words p a rem bw log)).length ≤ epayCap a := by
    have wl : (wordsB a.B).length = 1 + 2 * (a.n * a.n) := by rw [wordsB_length, Nat.mul_assoc]
    have h6 : (p.handle a).length = 6 := rfl
    unfold epayCap payCap
    simp [terminalSrcs, ESrc.words, wl, bwLen, h6]
    omega
  have hsl : terminalSrcs.length = 4 := rfl
  exact ⟨u, _, st, by unfold eprepCost; omega, same, staged⟩

/-! ## Reception (`recvCode6`) on `p.window a` -/

def recvRegs6 : Finset ℕ := {3, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 37}

def EMode.target (md : EMode) (sv' n ll : ℕ) : ℕ := match md with
  | .over => sv' + 5 + (n + n)
  | .append => sv' + 5 + (n + n) + ll
  | .best => sv' + 5

def EMode.copied (md : EMode) (n : ℕ) (zs : List ℤ) : List ℤ := match md with
  | .best => zs.take (2 * n)
  | _ => zs

def EMode.logOf (md : EMode) (log y : List ℤ) : List ℤ := match md with
  | .over => y.drop 1
  | .append => log ++ y.drop 1
  | .best => log

def EMode.bestOf (md : EMode) (n : ℕ) (bw y : List ℤ) : List ℤ := match md with
  | .best => (y.drop 1).take (2 * n)
  | _ => bw

def EMode.newLen (md : EMode) (ll k : ℕ) : ℕ := match md with
  | .over => k
  | .append => ll + k
  | .best => ll

private theorem block_ra6 {W : Window} {m : Memory} {P l cp L : ℕ} (above : 257 < P)
    (lo : P + l + 7 < cp) (room : cp + L + 1 ≤ W.hi) (pos : 1 ≤ L)
    (base : m 0 = P) (head : m P = l) (child : m (P + l + 7) = cp) (len : m cp = L) :
    let u := evalBlock recvA6 m
    Steps W (Layered.block recvA6) m u 12 ∧
      SameOutside ({7, 8, 10, 11, 12, 13, 14, 16, 18, 37} : Finset ℕ) m u ∧
      u 7 = cp ∧ u 8 = 0 ∧ u 10 = 1 ∧ u 12 = (P + l + 7 : ℕ) ∧ u 13 = (cp + 1 : ℕ) ∧
      u 14 = (L - 1 : ℕ) ∧ u 16 = (cp + 2 : ℕ) ∧ u 18 = (L - 1 : ℕ) := by
  let tr : List Words.Instruction :=
    [.lit 10 1, .lit 37 7, .load 11 0 P l, .add 12 0 11 P l, .add 12 12 37 (P + l) 7,
     .load 7 12 (P + l + 7) cp, .add 13 7 10 cp 1, .load 14 7 cp L, .sub 14 14 10 L 1,
     .add 16 13 10 (cp + 1) 1, .lit 8 0, .add 18 14 8 (L - 1) 0]
  have ok : Words.valid W ({7, 8, 10, 11, 12, 13, 14, 16, 18, 37} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, base, head, child, len] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
  change evalBlock recvA6 m = _ at e
  refine ⟨Steps.block recvA6 safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
     Finsupp.update_apply] <;> omega

private theorem block_rb6 {W : Window} {m : Memory} {P sv' n ll : ℕ} (above : 257 < P)
    (lo : P + 1 < sv') (room : sv' + 5 + (n + n) ≤ W.hi) (llHi : ll ≤ W.hi) (base : m 0 = P)
    (one : m 10 = 1) (spill : m 12 = sv') (dim : m (P + 1) = n) (s3 : m (sv' + 3) = ll) :
    let u := evalBlock recvB m
    Steps W (Layered.block recvB) m u 9 ∧ SameOutside ({21, 22, 23, 24, 25, 26} : Finset ℕ) m u ∧
      u 22 = (sv' + 5 : ℕ) ∧ u 23 = (n + n : ℕ) ∧ u 24 = (sv' + 5 + (n + n) : ℕ) ∧
      u 25 = (sv' + 3 : ℕ) ∧ u 26 = ll := by
  let tr : List Words.Instruction :=
    [.lit 21 5, .add 22 12 21 sv' 5, .add 23 0 10 P 1, .load 23 23 (P + 1) n, .add 23 23 23 n n,
     .add 24 22 23 (sv' + 5) (n + n), .lit 25 3, .add 25 12 25 sv' 3, .load 26 25 (sv' + 3) ll]
  have ok : Words.valid W ({21, 22, 23, 24, 25, 26} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
       Words.Instruction.value, Finsupp.update_apply, base, one, spill, dim, s3] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
  change evalBlock recvB m = _ at e
  refine ⟨Steps.block recvB safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
     Finsupp.update_apply]

private theorem flag_block6 {W : Window} {m : Memory} {cp : ℕ} {y0 : ℤ} (room : cp + 1 < W.hi)
    (bank : 256 < W.hi) (cur : m 13 = (cp + 1 : ℕ)) (one : m 10 = 1) (val : m (cp + 1) = y0)
    (word : bits y0 ≤ (W.env 0).width) :
    let u := evalBlock flagOps m
    Steps W (Layered.block flagOps) m u 2 ∧ SameOutside ({3} : Finset ℕ) m u ∧ u 3 = y0 + 1 := by
  have oneW : bits (1 : ℤ) ≤ (W.env 0).width := Rank.address_word W (by omega : 1 ≤ W.hi)
  let tr : List Signed.Line := [.load 3 13 (cp + 1) y0, .add 3 3 10 y0 1]
  have ok : Signed.valid W ({3} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr, Signed.valid, Signed.Line.allowed, Signed.Line.put, Signed.Line.dest, Signed.Line.value,
       Finsupp.update_apply, cur, one, val, word, oneW] <;> trace_valid
  obtain ⟨safe, fr, e⟩ := Signed.trace bank ok
  change evalBlock flagOps m = _ at e
  refine ⟨Steps.block flagOps safe, evalBlock_frame fr, ?_⟩
  rw [e]
  simp [tr, Signed.replay, Signed.Line.put, Signed.Line.dest, Signed.Line.value,
    Layered.Refines.Arithmetic.eval]

private theorem dst_block6 {W : Window} {m : Memory} (md : EMode) {sv' n ll k : ℕ}
    (bank : 256 < W.hi) (room : sv' + 5 + (n + n) + ll ≤ W.hi) (_kHi : k ≤ W.hi)
    (zero : m 8 = 0) (r18 : m 18 = k) (best : m 22 = (sv' + 5 : ℕ)) (twoN : m 23 = (n + n : ℕ))
    (logStart : m 24 = (sv' + 5 + (n + n) : ℕ)) (cnt : m 26 = ll) :
    let u := evalBlock md.dst m
    Steps W (Layered.block md.dst) m u md.dst.length ∧
      SameOutside ({17, 18} : Finset ℕ) m u ∧
      u 17 = (md.target sv' n ll : ℕ) ∧
      u 18 = (if md = .best then n + n else k : ℕ) := by
  cases md
  · let tr : List Words.Instruction := [.add 17 24 8 (sv' + 5 + (n + n)) 0]
    have ok : Words.valid W ({17, 18} : Finset ℕ) tr m := by
      simp (config := {failIfUnchanged := false}) (disch := omega)
        [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
         Words.Instruction.value, logStart, zero] <;> trace_valid
    obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
    change evalBlock [.add 17 24 8] m = _ at e
    refine ⟨Steps.block _ safe, evalBlock_frame fr, ?_⟩
    change (evalBlock [.add 17 24 8] m) 17 = _ ∧ (evalBlock [.add 17 24 8] m) 18 = _
    rw [e]
    simp [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
      Finsupp.update_apply, r18, EMode.target]
  · let tr : List Words.Instruction := [.add 17 24 26 (sv' + 5 + (n + n)) ll]
    have ok : Words.valid W ({17, 18} : Finset ℕ) tr m := by
      simp (config := {failIfUnchanged := false}) (disch := omega)
        [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
         Words.Instruction.value, logStart, cnt] <;> trace_valid
    obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
    change evalBlock [.add 17 24 26] m = _ at e
    refine ⟨Steps.block _ safe, evalBlock_frame fr, ?_⟩
    change (evalBlock [.add 17 24 26] m) 17 = _ ∧ (evalBlock [.add 17 24 26] m) 18 = _
    rw [e]
    simp [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
      Finsupp.update_apply, r18, EMode.target]
  · let tr : List Words.Instruction := [.add 17 22 8 (sv' + 5) 0, .add 18 23 8 (n + n) 0]
    have ok : Words.valid W ({17, 18} : Finset ℕ) tr m := by
      simp (config := {failIfUnchanged := false}) (disch := omega)
        [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
         Words.Instruction.value, Finsupp.update_apply, best, twoN, zero] <;> trace_valid
    obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
    change evalBlock [.add 17 22 8, .add 18 23 8] m = _ at e
    refine ⟨Steps.block _ safe, evalBlock_frame fr, ?_⟩
    change (evalBlock [.add 17 22 8, .add 18 23 8] m) 17 = _ ∧
      (evalBlock [.add 17 22 8, .add 18 23 8] m) 18 = _
    rw [e]
    simp [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
      Finsupp.update_apply, EMode.target]

private theorem recv_tail6 {W : Window} (md : EMode) {m : Memory} {sv' ll k : ℕ}
    (high : 257 < sv') (room : sv' + 3 < W.hi) (hi : ll + k ≤ W.hi)
    (h25 : m 25 = (sv' + 3 : ℕ)) (h26 : m 26 = ll) (h14 : m 14 = k) (old : m (sv' + 3) = ll) :
    ∃ u, Steps W (Layered.block md.tail) m u md.tail.length ∧
      SameOutside ({27, sv' + 3} : Finset ℕ) m u ∧
      u (sv' + 3) = (md.newLen ll k : ℕ) := by
  cases md
  · let tr : List Words.Instruction := [.store 25 14 (sv' + 3) k]
    have ok : Words.valid W ({27, sv' + 3} : Finset ℕ) tr m := by
      simp (config := {failIfUnchanged := false}) (disch := omega)
        [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
         Words.Instruction.value, h25, h14] <;> trace_valid
    obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
    change evalBlock [.store 25 14] m = _ at e
    refine ⟨_, Steps.block _ safe, evalBlock_frame fr, ?_⟩
    change (evalBlock [.store 25 14] m) (sv' + 3) = _
    rw [e]
    simp [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
      EMode.newLen]
  · let tr : List Words.Instruction := [.add 27 26 14 ll k, .store 25 27 (sv' + 3) (ll + k)]
    have ok : Words.valid W ({27, sv' + 3} : Finset ℕ) tr m := by
      simp (config := {failIfUnchanged := false}) (disch := omega)
        [tr, Words.valid, Words.Instruction.legal, Words.Instruction.put, Words.Instruction.dest,
         Words.Instruction.value, Finsupp.update_apply, h25, h26, h14] <;> trace_valid
    obtain ⟨safe, fr, e⟩ := Words.trace (show ctl < W.hi by change 256 < W.hi; omega) ok
    change evalBlock [.add 27 26 14, .store 25 27] m = _ at e
    refine ⟨_, Steps.block _ safe, evalBlock_frame fr, ?_⟩
    change (evalBlock [.add 27 26 14, .store 25 27] m) (sv' + 3) = _
    rw [e]
    simp [tr, Words.replay, Words.Instruction.put, Words.Instruction.dest, Words.Instruction.value,
      EMode.newLen]
  · exact ⟨m, Steps.skip W m, SameOutside.refl _ _, old⟩

private theorem recv_core6 {W : Window} (md : EMode) {u : Memory} {P l cp n ll : ℕ}
    {z : ℤ} {zs : List ℤ}
    (above : 257 < P) (lpos : 1 ≤ l) (room : cp + zs.length + 2 ≤ W.hi)
    (bestGe : md = .best → 2 * n ≤ zs.length)
    (tgt : md.target (P + l + 7) n ll + (md.copied n zs).length < cp)
    (logHi : P + l + 7 + 5 + (n + n) + ll ≤ W.hi)
    (base : u 0 = P) (head : u P = l) (child : u (P + l + 7) = cp)
    (len : u cp = (zs.length + 1 : ℕ)) (dim : u (P + 1) = n) (s3 : u (P + l + 7 + 3) = ll)
    (pkt : Stored u (cp + 1) (z :: zs))
    (zWord : bits z ≤ (W.env 0).width)
    (words : ∀ x ∈ md.copied n zs, bits x ≤ (W.env 0).width) :
    ∃ v j, Steps W (recvCore6 md) u v j ∧
      j ≤ 29 + 8 * (md.copied n zs).length ∧
      SameOutside (recvRegs6 ∪
        Main.Impl.Leaf.Copy.writes (md.target (P + l + 7) n ll) (md.copied n zs).length) u v ∧
      Stored v (md.target (P + l + 7) n ll) (md.copied n zs) ∧
      v 3 = z + 1 ∧ v 14 = zs.length ∧ v 25 = (P + l + 7 + 3 : ℕ) ∧ v 26 = ll := by
  have tlo : P + l + 7 + 5 ≤ md.target (P + l + 7) n ll := by
    cases md <;> simp only [EMode.target] <;> omega
  obtain ⟨tag, rest⟩ := stored_cons.mp pkt
  obtain ⟨sa, fa, a7, a8, a10, a12, a13, a14, a16, a18⟩ :=
    block_ra6 (W := W) (m := u) (P := P) (l := l) (cp := cp) (L := zs.length + 1)
      above (by omega) (by omega) (by omega) base head child len
  rw [Nat.add_sub_cancel] at a14 a18
  set ua := evalBlock recvA6 u
  have ka : ∀ i, i ∉ ({7, 8, 10, 11, 12, 13, 14, 16, 18, 37} : Finset ℕ) → ua i = u i := fa
  obtain ⟨sb, fb, b22, b23, b24, b25, b26⟩ :=
    block_rb6 (W := W) (m := ua) (P := P) (sv' := P + l + 7) (n := n) (ll := ll)
      above (by omega) (by omega) (by omega) ((ka 0 (by decide)).trans base) a10 a12
      ((ka _ (by simp; omega)).trans dim) ((ka _ (by simp; omega)).trans s3)
  set ub := evalBlock recvB ua
  have kb : ∀ i, i ∉ ({21, 22, 23, 24, 25, 26} : Finset ℕ) → ub i = ua i := fb
  obtain ⟨sf, ff, f3⟩ := flag_block6 (W := W) (m := ub) (cp := cp) (y0 := z) (by omega) (by omega)
    ((kb 13 (by decide)).trans a13) ((kb 10 (by decide)).trans a10)
    ((kb _ (by simp; omega)).trans ((ka _ (by simp; omega)).trans tag)) zWord
  set uf := evalBlock flagOps ub
  have kf : ∀ i, i ∉ ({3} : Finset ℕ) → uf i = ub i := ff
  obtain ⟨sd, fd, d17, d18⟩ := dst_block6 (W := W) (m := uf) md (sv' := P + l + 7) (n := n)
    (ll := ll) (k := zs.length) (by omega) logHi (by omega)
    ((kf 8 (by decide)).trans ((kb 8 (by decide)).trans a8))
    ((kf 18 (by decide)).trans ((kb 18 (by decide)).trans a18))
    ((kf 22 (by decide)).trans b22) ((kf 23 (by decide)).trans b23)
    ((kf 24 (by decide)).trans b24) ((kf 26 (by decide)).trans b26)
  set ud := evalBlock md.dst uf
  have kd : ∀ i, i ∉ ({17, 18} : Finset ℕ) → ud i = uf i := fd
  have back : ∀ i, 257 < i → ud i = u i := fun i hi' =>
    (kd i (by simp; omega)).trans ((kf i (by simp; omega)).trans
      ((kb i (by simp; omega)).trans (ka i (by simp; omega))))
  have hcop_len : (md.copied n zs).length = if md = .best then n + n else zs.length := by
    cases md
    · simp [EMode.copied]
    · simp [EMode.copied]
    · have hge := bestGe rfl
      simp only [EMode.copied, List.length_take, min_eq_left hge, reduceCtorEq, ↓reduceIte]
      omega
  have cur : Main.Impl.Leaf.Copy.Cursor ud (cp + 2) (md.target (P + l + 7) n ll)
      (md.copied n zs).length :=
    ⟨(kd 16 (by decide)).trans ((kf 16 (by decide)).trans ((kb 16 (by decide)).trans a16)),
     d17, by rw [hcop_len]; exact d18⟩
  have restUd : Stored ud (cp + 2) zs :=
    stored_keep (by simpa [Nat.add_assoc] using rest) (fun i lo _ => back i (by omega))
  have data : Stored ud (cp + 2) (md.copied n zs) := by
    cases md <;> simp only [EMode.copied]
    · exact restUd
    · exact restUd
    · exact stored_take restUd _
  have copLe : (md.copied n zs).length ≤ zs.length := by
    cases md <;> simp [EMode.copied]
  obtain ⟨uc, sc, fc, stc⟩ := Main.Impl.Leaf.Copy.path (w := W) (xs := md.copied n zs) (m := ud)
    (src := cp + 2) (dst := md.target (P + l + 7) n ll)
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) cur data words
  have kc : ∀ i, i ∉ Main.Impl.Leaf.Copy.writes (md.target (P + l + 7) n ll)
      (md.copied n zs).length → uc i = ud i := fc
  have reg : ∀ r, r ≤ 15 → uc r = ud r := fun r hr => kc r (Main.Impl.Leaf.Copy.reg_outside
    (by simp [Main.Impl.Leaf.Copy.bankWrites]; omega) (by omega))
  have reg' : ∀ r, 21 ≤ r → r ≤ 255 → uc r = ud r := fun r lo hi' =>
    kc r (Main.Impl.Leaf.Copy.reg_outside
      (by simp [Main.Impl.Leaf.Copy.bankWrites]; omega) (by omega))
  have hdst_len : md.dst.length ≤ 2 := by cases md <;> simp [EMode.dst]
  refine ⟨uc, _, sa.seq (sb.seq (sf.seq (sd.seq sc))), by omega, ?_, stc, ?_, ?_, ?_, ?_⟩
  · refine (fa.mono ?_).trans ((fb.mono ?_).trans ((ff.mono ?_).trans
      ((fd.mono ?_).trans (fc.mono Finset.subset_union_right)))) <;> intro i hi' <;>
    simp only [recvRegs6, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hi' ⊢ <;> omega
  · rw [reg 3 (by omega), kd 3 (by decide)]; exact f3
  · rw [reg 14 (by omega), kd 14 (by decide), kf 14 (by decide), kb 14 (by decide)]; exact a14
  · rw [reg' 25 (by omega) (by omega), kd 25 (by decide), kf 25 (by decide)]
    exact b25.trans (by push_cast; ring)
  · rw [reg' 26 (by omega) (by omega), kd 26 (by decide), kf 26 (by decide)]; exact b26

def erecvCost (a : Input) : ℕ := 31 + 8 * (logCap a + 2 * a.n)

theorem erecv_path {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi) (fit : sized w a (treeDepth a.n + 20) (seeded a))
    (md : EMode) {site : Main.Site} {rem : ℕ} {bw log y : List ℤ} {u : Memory}
    (bwLen : bw.length = 2 * a.n) (ne : y ≠ [])
    (zWord : bits y.headI ≤ ((p.window a).env 0).width)
    (words : ∀ x ∈ md.copied a.n (y.drop 1), bits x ≤ ((p.window a).env 0).width)
    (bestGe : md = .best → 1 + 2 * a.n ≤ y.length)
    (cap : log.length ≤ logCap a)
    (copBound : (md.copied a.n (y.drop 1)).length ≤ logCap a + 2 * a.n)
    (fits' : (enumSaved p a w (kid a w) rem (md.bestOf a.n bw y) (md.logOf log y)).length + 1 ≤
      page a.n a.S)
    (res : Resumed w (kid a w) site (seeded a) (enumSaved p a w (kid a w) rem bw log) y u) :
    ∃ v j, Steps (p.window a) (recvCode6 md) u v j ∧ j ≤ erecvCost a ∧
      SameOutside (footprint w) u v ∧
      EHome p a w (kid a w) rem (md.bestOf a.n bw y) (md.logOf log y) v ∧
      PacketData (kid a w) y (v.update 0 (kid a w).ptr) ∧ v 3 = y.headI + 1 := by
  let W := p.window a
  have hiW : w.hi ≤ W.hi := hi.trans (Image.windowBounds p a).1
  obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil ne
  simp only [List.headI_cons, List.drop_succ_cons, List.drop_zero] at zWord words copBound
  have above := w.above
  have geo := kid_geometry a w
  have hl := seeded_length' a
  have pr := enumPage_room a
  have big : w.ptr + (seeded a).length + 1 + (treeDepth a.n + 20) * page a.n a.S ≤ w.hi := fit.1
  have pageLe : page a.n a.S ≤ (treeDepth a.n + 20) * page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  have cpv : (kid a w).ptr = w.ptr + (seeded a).length + 1 + page a.n a.S := geo.ptr
  obtain ⟨q, sq⟩ : ∃ q, a.n * a.n = q := ⟨_, rfl⟩
  rw [sq] at hl
  obtain ⟨p1, p2, p257, proom, phd, pst⟩ := packet_view (by omega) res.packet
  rw [geo.top] at p2 proom
  simp only [List.length_cons] at p257 proom phd bestGe
  have fullHome := EHome.ofFullSaved res.base p1 (by rw [p2]) res.parent res.saved
  set sv' := w.ptr + (seeded a).length + 7 with hsv'
  obtain ⟨s0, s1, s2, s3, s4, sb, sl⟩ := saved_iff.mp fullHome.saved
  have sd := seededAt res.parent
  rw [enumSaved_length] at fits'
  have bestGe' : md = .best → 2 * a.n ≤ zs.length := fun h => by have := bestGe h; omega
  have tgt : md.target sv' a.n log.length + (md.copied a.n zs).length < (kid a w).ptr := by
    cases md <;> simp only [EMode.target, EMode.copied, EMode.bestOf, EMode.logOf,
      List.length_append, List.length_drop, List.length_cons, List.length_take] at fits' ⊢
    · omega
    · omega
    · have := bestGe' rfl; simp [min_eq_left this] at fits' ⊢; omega
  have tlo : sv' + 5 ≤ md.target sv' a.n log.length := by
    cases md <;> simp only [EMode.target] <;> omega
  obtain ⟨v, jc, st, hjc, fr, stv, v3, v14, v25, v26⟩ :=
    recv_core6 (W := W) md (u := u) (P := w.ptr) (l := (seeded a).length)
      (cp := (kid a w).ptr) (n := a.n) (ll := log.length) (z := z) (zs := zs)
      above (by omega) (by omega) bestGe' tgt (by omega)
      res.base sd.head s0 phd sd.dim s3 pst zWord words
  generalize hdst : md.target sv' a.n log.length = dst at fr stv tgt tlo
  generalize hcl : (md.copied a.n zs).length = cl at fr hjc tgt copBound
  have kv : ∀ i, 257 < i → (i < dst ∨ dst + cl ≤ i) → v i = u i := fun i lo h =>
    fr i (by
      simp only [recvRegs6, Main.Impl.Leaf.Copy.writes, Main.Impl.Leaf.Copy.bankWrites,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
      omega)
  have kr : ∀ r, r ≤ 2 → v r = u r := fun r hr =>
    fr r (by
      simp only [recvRegs6, Main.Impl.Leaf.Copy.writes, Main.Impl.Leaf.Copy.bankWrites,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
      omega)
  obtain ⟨t, stt, ft, t3⟩ := recv_tail6 (W := W) md (m := v) (sv' := sv')
    (ll := log.length) (k := zs.length)
    (by omega) (by omega) (by omega) v25 v26 v14 ((kv _ (by omega) (Or.inl (by omega))).trans s3)
  have kt : ∀ i, i ∉ ({27, sv' + 3} : Finset ℕ) → t i = v i := ft
  have back : ∀ i, 257 < i → i ≠ sv' + 3 → (i < dst ∨ dst + cl ≤ i) → t i = u i :=
    fun i lo ne' h => (kt i (by simp; omega)).trans (kv i lo h)
  have tr : ∀ r, r ≤ 2 → t r = u r := fun r hr => (kt r (by simp; omega)).trans (kr r hr)
  refine ⟨t, _, st.seq stt, ?_, ?_, ⟨(tr 0 (by omega)).trans res.base,
    (tr 1 (by omega)).trans p1, (tr 2 (by omega)).trans p2, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have htl : md.tail.length ≤ 2 := by cases md <;> simp [EMode.tail]
    unfold erecvCost; omega
  · refine (fr.mono ?_).trans (ft.mono ?_) <;> intro i hi' <;>
    simp only [recvRegs6, Main.Impl.Leaf.Copy.writes, Main.Impl.Leaf.Copy.bankWrites,
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hi' <;>
    simp only [footprint, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] <;> omega
  · exact stored_keep res.parent (fun i lo hi' => back i (by omega) (by simp at hi'; omega)
      (Or.inl (by simp at hi'; omega)))
  · exact stored_keep fullHome.handle (fun i lo hi' => back i (by omega)
      (by simp [Prices.handle] at hi'; omega) (Or.inl (by simp [Prices.handle] at hi'; omega)))
  · have keepLow : ∀ i, sv' ≤ i → i < dst → i ≠ sv' + 3 → t i = u i :=
      fun i lo hi' ne' => back i (by omega) ne' (Or.inl hi')
    have newLenEq : (md.logOf log (z :: zs)).length = md.newLen log.length zs.length := by
      cases md <;> simp [EMode.logOf, EMode.newLen]
    refine saved_iff.mpr ⟨(keepLow _ le_rfl (by omega) (by omega)).trans s0,
      (keepLow _ (by omega) (by omega) (by omega)).trans s1,
      (keepLow _ (by omega) (by omega) (by omega)).trans s2,
      by rw [t3, newLenEq],
      (keepLow _ (by omega) (by omega) (by omega)).trans s4, ?_, ?_⟩
    all_goals cases md <;> simp only [EMode.target, EMode.copied] at hdst hcl stv <;> subst hdst hcl
    · change Stored t (sv' + 5) bw
      exact stored_keep sb (fun i lo hi' => keepLow i (by omega) (by rw [bwLen] at hi'; omega) (by omega))
    · change Stored t (sv' + 5) bw
      exact stored_keep sb (fun i lo hi' => keepLow i (by omega) (by rw [bwLen] at hi'; omega) (by omega))
    · change Stored t (sv' + 5) (zs.take (2 * a.n))
      exact stored_keep stv (fun i lo hi' => kt i (by simp; omega))
    · change Stored t (sv' + 5 + bw.length) zs
      rw [show sv' + 5 + bw.length = sv' + 5 + (a.n + a.n) by rw [bwLen]; ring]
      exact stored_keep stv (fun i lo hi' => kt i (by simp; omega))
    · change Stored t (sv' + 5 + bw.length) (log ++ zs)
      refine stored_append.mpr ⟨stored_keep sl (fun i lo hi' => back i (by omega) (by omega)
        (Or.inl (by rw [bwLen] at lo hi'; omega))), ?_⟩
      rw [show sv' + 5 + bw.length + log.length = sv' + 5 + (a.n + a.n) + log.length by rw [bwLen]; ring]
      exact stored_keep stv (fun i lo hi' => kt i (by simp; omega))
    · change Stored t (sv' + 5 + (zs.take (2 * a.n)).length) log
      have hz := bestGe' rfl
      have htk : (zs.take (2 * a.n)).length = 2 * a.n := by rw [List.length_take, min_eq_left hz]
      rw [htk]
      rw [bwLen] at sl
      exact stored_keep sl (fun i lo hi' => back i (by omega) (by omega) (Or.inr (by omega)))
  · refine packet_of_view (by omega) ((tr 1 (by omega)).trans p1)
      (by rw [tr 2 (by omega), p2, geo.top]) ?_ (by rw [geo.top]; simpa using proom) ?_ ?_
    · have k257 : t 257 = u 257 := (kt 257 (by simp; try omega)).trans (fr 257 (by
        simp only [recvRegs6, Main.Impl.Leaf.Copy.writes, Main.Impl.Leaf.Copy.bankWrites,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]; omega))
      rw [k257, p257, List.length_cons]
    · rw [back _ (by omega) (by omega) (Or.inr (by omega)), phd, List.length_cons]
    · intro i hi'
      rw [back _ (by omega) (by omega) (Or.inr (by omega))]
      exact pst i hi'
  · rw [kt 3 (by simp; try omega)]; exact v3

structure ELanded (p : Prices) (a : Input) (w c : Window) (site : Main.Site)
    (rem : ℕ) (bw log y : List ℤ) (u : Memory) : Prop where
  home : EHome p a w c rem (siteBest site bw y) (siteLog site log y) u
  packet : PacketData c y (u.update 0 c.ptr)
  flag : u 3 = y.headI + 1

theorem ELanded.unique {p : Prices} {a : Input} {w c : Window} {site : Main.Site}
    {rem : ℕ} {bw log y y' : List ℤ} {u : Memory}
    (h : ELanded p a w c site rem bw log y u) (h' : ELanded p a w c site rem bw log y' u) :
    y = y' := packet_words_unique h.packet h'.packet

theorem searchReceive_path {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi) (fit : sized w a (treeDepth a.n + 20) (seeded a))
    {k : SearchSite} (hk : k ≠ .reportBudget) {rem : ℕ} {bw log y : List ℤ} {u : Memory}
    (bwLen : bw.length = 2 * a.n) (ne : y ≠ [])
    (words : ∀ z ∈ y, bits z ≤ payloadBits a)
    (cap : log.length ≤ logCap a) (cap' : (siteLog k.original log y).length ≤ logCap a)
    (fits' : (enumSaved p a w (kid a w) rem bw (siteLog k.original log y)).length + 1 ≤ page a.n a.S)
    (res : Resumed w (kid a w) k.original (seeded a)
      (enumSaved p a w (kid a w) rem bw log) y u) :
    ∃ v j, Steps (p.window a) (searchReceive k) u v j ∧ j ≤ erecvCost a ∧
      SameOutside (footprint w) u v ∧ ELanded p a w (kid a w) k.original rem bw log y v := by
  have hwide := payload_le_global_width p a
  have hmd_best : (searchMode k).bestOf a.n bw y = bw := by
    cases k <;> simp [searchMode, EMode.bestOf]
  have hmd_log : (searchMode k).logOf log y = siteLog k.original log y := by
    cases k <;> first | exact absurd rfl hk | rfl
  have hsite_best : siteBest k.original bw y = bw := by
    cases k <;> first | exact absurd rfl hk | rfl
  have hcop : (searchMode k).copied a.n (y.drop 1) = y.drop 1 := by
    cases k <;> simp [searchMode, EMode.copied]
  have hhead_mem : y.headI ∈ y := by
    obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil ne
    simp
  have hdrop_len : (y.drop 1).length ≤ logCap a + 2 * a.n := by
    have hle : (y.drop 1).length ≤ (siteLog k.original log y).length := by
      cases k <;> first | exact absurd rfl hk | simp [siteLog, SearchSite.original]
    omega
  have fits'' : (enumSaved p a w (kid a w) rem ((searchMode k).bestOf a.n bw y)
      ((searchMode k).logOf log y)).length + 1 ≤ page a.n a.S := by
    rw [hmd_best, hmd_log]
    exact fits'
  have hcop_len : ((searchMode k).copied a.n (y.drop 1)).length ≤ logCap a + 2 * a.n := by
    rw [hcop]; exact hdrop_len
  obtain ⟨v, j, st, cost, same, home, pk, flg⟩ := erecv_path (p := p) (a := a) (w := w)
    (site := k.original) (rem := rem) (bw := bw) (log := log) (y := y) (u := u)
    hi fit (searchMode k) bwLen ne
    ((words _ hhead_mem).trans hwide)
    (fun x hx => (words x (List.mem_of_mem_drop (hcop ▸ hx))).trans hwide)
    (fun h => by cases k <;> simp [searchMode] at h)
    cap hcop_len fits'' res
  rw [hmd_best, hmd_log, ← hsite_best] at home
  exact ⟨v, j, st, cost, same, ⟨home, pk, flg⟩⟩

theorem receiveTerminal_path {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi) (fit : sized w a (treeDepth a.n + 20) (seeded a))
    {rem : ℕ} {bw bw' log reply y : List ℤ} {u : Memory}
    (hy : y = reply ++ bw' ++ p.handle a)
    (hrepLen : reply.length = 1) (bwLen : bw.length = 2 * a.n) (bwLen' : bw'.length = 2 * a.n)
    (repWord : ∀ z ∈ reply, bits z ≤ payloadBits a)
    (bwWords : ∀ z ∈ bw', bits z ≤ payloadBits a)
    (cap : log.length ≤ logCap a)
    (res : Resumed w (kid a w) .round (seeded a)
      (enumSaved p a w (kid a w) rem bw log) y u) :
    ∃ v j, Steps (p.window a) receiveTerminal u v j ∧ j ≤ erecvCost a ∧
      SameOutside (footprint w) u v ∧
      EHome p a w (kid a w) rem bw' log v ∧
      PacketData (kid a w) y (v.update 0 (kid a w).ptr) := by
  have hwide := payload_le_global_width p a
  have ne : y ≠ [] := by
    intro e
    have h0 : y.length = 0 := by simp [e]
    rw [hy, List.length_append, List.length_append, hrepLen] at h0
    omega
  have hdrop : (y.drop 1).take (2 * a.n) = bw' := by
    rw [hy, List.append_assoc, List.drop_left' hrepLen, List.take_left' bwLen']
  have hhead : y.headI ∈ reply := by
    cases reply with
    | nil => simp at hrepLen
    | cons r rs =>
      simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hrepLen
      subst hrepLen
      simp [hy]
  have hy_len : 1 + 2 * a.n ≤ y.length := by
    rw [hy, List.length_append, List.length_append, hrepLen, bwLen']
    omega
  have hbest_eq : EMode.best.bestOf a.n bw y = bw' := hdrop
  have hlog_eq : EMode.best.logOf log y = log := rfl
  have hcop_eq : EMode.best.copied a.n (y.drop 1) = bw' := hdrop
  have hcop_len : (EMode.best.copied a.n (y.drop 1)).length ≤ logCap a + 2 * a.n := by
    rw [hcop_eq, bwLen']; omega
  have fits' : (enumSaved p a w (kid a w) rem (EMode.best.bestOf a.n bw y)
      (EMode.best.logOf log y)).length + 1 ≤ page a.n a.S := by
    rw [hbest_eq, hlog_eq]
    exact enumFits_of_cap p w (kid a w) rem bwLen' cap
  obtain ⟨v, j, st, cost, same, home, pk, _⟩ := erecv_path (p := p) (a := a) (w := w)
    (site := .round) (rem := rem) (bw := bw) (log := log) (y := y) (u := u)
    hi fit .best bwLen ne
    ((repWord _ hhead).trans hwide)
    (fun x hx => by rw [hcop_eq] at hx; exact (bwWords x hx).trans hwide)
    (fun _ => hy_len) cap hcop_len fits' res
  rw [hbest_eq, hlog_eq] at home
  exact ⟨v, j, st, cost, same, home, pk⟩

end LinftySVP.Layered.Enumeration.Impl.Basic
