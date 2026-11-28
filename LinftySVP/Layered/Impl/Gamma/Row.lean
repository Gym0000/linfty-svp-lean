import LinftySVP.Layered.Impl.Gamma.Arithmetic

/-! One physical row of the replacement column. The scan reads canonical
input pairs and the original digits. It reduces only once, after division by p. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Row

open Algorithm Structured Kit
open scoped BigOperators

structure Data where
  length : ℕ
  basis : ℕ
  digits : ℕ
  p : ℕ
  coeff : ℤ
  entry : ℕ → ℚ
  digit : ℕ → ℕ

def Data.residue (d : Data) (i : ℕ) := ((d.digit i : ℤ) * d.coeff) % d.p

def Data.raw (d : Data) : ℕ → ℤ × ℕ
  | 0 => (0,1)
  | i+1 =>
    let (a,b) := d.raw i
    let q := d.entry i
    (a*q.den + q.num*(d.residue i)*b, b*q.den)

theorem Data.den_pos (d : Data) (i : ℕ) : 0 < (d.raw i).2 := by
  induction i with
  | zero => change 0 < 1; decide
  | succ i ih => exact Nat.mul_pos ih (d.entry i).den_pos

def Data.value (d : Data) (i : ℕ) : ℚ :=
  Rat.normalize (d.raw i).1 (d.raw i).2 (d.den_pos i).ne'

theorem Data.value_eq (d : Data) (hp : 0 < d.p) (i : ℕ) :
    d.value i = ∑ j ∈ Finset.range i, d.entry j * (d.residue j : ℚ) := by
  induction i with
  | zero => simp [Data.value, Data.raw, Rat.normalize_eq_mkRat, Rat.mkRat_eq_div]
  | succ i ih =>
    have hz : 0 ≤ d.residue i := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have cast : ((d.residue i).toNat : ℤ) = d.residue i := Int.toNat_of_nonneg hz
    have castRat : ((d.residue i).toNat : ℚ) = (d.residue i : ℚ) := by
      rw [← Int.cast_natCast, cast]
    rw [Finset.sum_range_succ, ← ih]
    unfold Data.value
    have step := Arithmetic.add_weighted_entry (d.raw i).1 (d.den_pos i) (d.entry i)
      (d.residue i).toNat
    simpa only [Data.raw, Int.cast_natCast, cast, castRat] using step

structure Reads (d : Data) (m : Memory) : Prop where
  dim : m 5 = d.length
  modulus : m 6 = d.p
  one : m 9 = 1
  zero : m 10 = 0
  scale : m 13 = d.coeff
  vector : m 15 = d.digits
  basis : m 61 = d.basis
  numerator : ∀ i < d.length, m (d.basis+2*i) = (d.entry i).num
  denominator : ∀ i < d.length, m (d.basis+2*i+1) = (d.entry i).den
  digit : ∀ i < d.length, m (d.digits+i) = d.digit i

structure Cursor (d : Data) (m : Memory) (i : ℕ) : Prop where
  input : Reads d m
  numerator : m 58 = (d.raw i).1
  denominator : m 59 = (d.raw i).2
  basis : m 62 = ((d.basis+2*i : ℕ) : ℤ)
  digit : m 63 = ((d.digits+i : ℕ) : ℤ)
  left : m 64 = ((d.length-i : ℕ) : ℤ)

structure Room (d : Data) (w : Window) : Prop where
  basisStart : 256 < d.basis
  digitStart : 256 < d.digits
  basisEnd : d.basis+2*d.length ≤ w.hi
  digitEnd : d.digits+d.length ≤ w.hi

/-- Bounds on the actual arithmetic inputs, including cross-products read
by the addition and the unreduced pair read by the final gcd. -/
structure Widths (d : Data) (w : Window) (K : ℕ) : Prop where
  prime : addressBits d.p ≤ (w.env 0).width
  coeff : bits d.coeff ≤ (w.env 0).width
  digit : ∀ i < d.length, addressBits (d.digit i) ≤ (w.env 0).width
  prod : ∀ i < d.length, bits ((d.digit i : ℤ) * d.coeff) ≤ (w.env 0).width
  terms : ∀ i < d.length,
    let q := d.entry i
    let v := d.residue i
    let a := (d.raw i).1
    let b := (d.raw i).2
    ∀ z ∈ [a, (b : ℤ), q.num, (q.den : ℤ), v, q.num*v, q.num*v*b, a*q.den],
      bits z ≤ (w.env 0).width
  numerator : (d.raw d.length).1.natAbs ≤ K
  denominator : (d.raw d.length).2 * d.p ≤ K
  final : K.size ≤ (w.env 0).width

def init : Ops :=
  [.const 58 0, .const 59 1, .add 62 61 10, .add 63 15 10, .add 64 5 10]

def readTerm : Ops :=
  [.load 54 62, .add 62 62 9, .load 55 62, .add 62 62 9,
   .load 56 63, .mul 56 56 13, .emod 56 56 6, .add 63 63 9, .sub 64 64 9]

def body : Text := .seq (block readTerm) (block Arithmetic.accumulate)
def scan : Text := .seq (block init) (.whilePos 64 body)
def scanWrites : Finset ℕ := insert ctl (Finset.Icc 54 64 \ {61})

private theorem Room.control {d : Data} {w : Window} (h : Room d w) : ctl < w.hi := by
  change 256 < w.hi
  have := h.basisStart
  have := h.basisEnd
  omega

private theorem Room.bounded {d : Data} {w : Window} (_h : Room d w) {n : ℕ} (hn : n ≤ w.hi) :
    addressBits n ≤ (w.env 0).width := by
  change n.size ≤ w.width + (max w.hi 0).size + 2
  have := Nat.size_le_size hn
  simp
  omega

private theorem scan_keeps {d : Data} {w : Window} {m u : Memory} (r : Room d w)
    (h : Reads d m) (f : SameOutside scanWrites m u) : Reads d u := by
  have b := r.basisStart
  have v := r.digitStart
  have heap (j : ℕ) (hj : 256 < j) : j ∉ scanWrites := by
    simp [scanWrites, show ctl = 256 from rfl]
    omega
  exact ⟨(f 5 (by decide)).trans h.dim, (f 6 (by decide)).trans h.modulus,
    (f 9 (by decide)).trans h.one, (f 10 (by decide)).trans h.zero,
    (f 13 (by decide)).trans h.scale, (f 15 (by decide)).trans h.vector,
    (f 61 (by decide)).trans h.basis,
    fun i hi => (f _ (heap _ (by omega))).trans (h.numerator i hi),
    fun i hi => (f _ (heap _ (by omega))).trans (h.denominator i hi),
    fun i hi => (f _ (heap _ (by omega))).trans (h.digit i hi)⟩

private theorem init_run {d : Data} {w : Window} {m : Memory} (h : Reads d m) (r : Room d w) :
    let u := evalBlock init m
    Steps w (block init) m u 5 ∧ SameOutside scanWrites m u ∧ Cursor d u 0 := by
  have br := r.basisEnd
  have vr := r.digitEnd
  have regs := r.control
  have wn := r.bounded (n := d.length) (by omega)
  have wb := r.bounded (n := d.basis) (by omega)
  have wd := r.bounded (n := d.digits) (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.bounded (n := 1) (by change 256 < _ at regs; omega)
  have safe : safeBlock w init m := by
    simp [init, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.basis, h.vector, h.dim, h.zero, wb, wd, wn,
      one, show bits (0 : ℤ) = 0 from rfl]
    change 256 < _ at regs
    omega
  have touched : writesIn scanWrites init m := by
    simp [init, scanWrites, writesIn, Named.Op.lower, bank, Op.writeAddress]
  have f := evalBlock_frame touched
  refine ⟨Steps.block _ safe, f, scan_keeps r h f, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [init, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    Data.raw, h.basis, h.vector, h.dim, h.zero]

private theorem read_run {d : Data} {w : Window} {m : Memory} {i K : ℕ} (hi : i < d.length)
    (c : Cursor d m i) (r : Room d w) (width : Widths d w K) (hp : 0 < d.p) :
    let u := evalBlock readTerm m
    Steps w (block readTerm) m u 9 ∧ SameOutside scanWrites m u ∧
      Arithmetic.Accumulator u (d.raw i).1 (d.raw i).2 (d.entry i) (d.residue i).toNat ∧
      u 62 = ((d.basis+2*(i+1) : ℕ) : ℤ) ∧
      u 63 = ((d.digits+(i+1) : ℕ) : ℤ) ∧ u 64 = ((d.length-(i+1) : ℕ) : ℤ) := by
  let src := d.basis+2*i
  let idx := d.digits+i
  have br := r.basisEnd
  have vr := r.digitEnd
  have blo := r.basisStart
  have dlo := r.digitStart
  have regs := r.control
  change 256 < w.hi at regs
  have addrB : m 62 = (src : ℤ) := c.basis
  have addrD : m 63 = (idx : ℤ) := c.digit
  have fn (j : ℕ) (hj : j ≤ 256) : src ≠ j ∧ src+1 ≠ j ∧ idx ≠ j := by
    dsimp [src,idx]
    omega
  have num : m src = (d.entry i).num := c.input.numerator i hi
  have den : m (src+1) = ((d.entry i).den : ℤ) := c.input.denominator i hi
  have digit : m idx = (d.digit i : ℤ) := c.input.digit i hi
  have cbits := width.coeff
  have dbits := width.digit i hi
  have prod := width.prod i hi
  have terms := width.terms i hi
  have db : addressBits (d.entry i).den ≤ (w.env 0).width :=
    terms ((d.entry i).den : ℤ) (by simp)
  have ws := r.bounded (n := src) (by dsimp [src]; omega)
  have ws' : bits ((src : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (src : ℤ)+1 = (src+1 : ℕ) by simp]
    exact r.bounded (by dsimp [src]; omega)
  have wi := r.bounded (n := idx) (by dsimp [idx]; omega)
  have wl := r.bounded (n := d.length-i) (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.bounded (n := 1) (by omega)
  have cast : ((d.residue i).toNat : ℤ) = d.residue i :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  rw [Data.residue] at cast
  have safe : safeBlock w readTerm m := by
    simp [readTerm, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, c.input.one, c.input.modulus,
      c.input.scale, c.left, addrB, addrD, (by omega), fn, digit, width.prime, cbits, dbits, prod,
      ws, ws', wi, wl, one, num, den, terms (d.entry i).num (by simp), db]
    all_goals dsimp [src,idx] at *
    all_goals omega
  have touched : writesIn scanWrites readTerm m := by
    simp [readTerm, scanWrites, writesIn, Named.Op.lower, bank, Op.writeAddress]
  refine ⟨Steps.block _ safe, evalBlock_frame touched, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals simp [readTerm, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    c.input.one, c.input.modulus, c.input.scale, c.left, addrB, addrD, (by omega), fn,
    c.numerator, c.denominator, num, den, digit, cast, Data.residue]
  all_goals dsimp [src,idx] at *
  all_goals omega

private theorem advance {d : Data} {w : Window} {m : Memory} {i K : ℕ} (hi : i < d.length)
    (c : Cursor d m i) (r : Room d w) (width : Widths d w K) (hp : 0 < d.p) :
    ∃ u, Steps w body m u 14 ∧ SameOutside scanWrites m (u.update ctl 1) ∧
      Cursor d (u.update ctl 1) (i+1) := by
  obtain ⟨rpath, rframe, ready, rb, rd, rl⟩ := read_run hi c r width hp
  have cast : ((d.residue i).toNat : ℤ) = d.residue i :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have terms := width.terms i hi
  dsimp only at terms
  rw [← cast] at terms
  obtain ⟨apath, aframe, an, ad⟩ := Arithmetic.accumulate_run ready r.control terms
  have uframe := aframe.mono (show Arithmetic.accumulateWrites ⊆ scanWrites by decide)
  have frame := (rframe.trans uframe).update (show ctl ∈ scanWrites by simp [scanWrites]) 1
  refine ⟨_, rpath.seq apath, frame, scan_keeps r c.input frame, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Data.raw, cast, Finsupp.update_apply, show ctl = 256 from rfl] using an
  · simpa [Data.raw, Finsupp.update_apply, show ctl = 256 from rfl] using ad
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using
      (aframe 62 (by decide)).trans rb
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using
      (aframe 63 (by decide)).trans rd
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using
      (aframe 64 (by decide)).trans rl

private theorem loop {d : Data} {w : Window} {K : ℕ} (r : Room d w) (width : Widths d w K)
    (hp : 0 < d.p) : ∀ left i, i+left = d.length → ∀ m, Cursor d m i →
      ∃ u, Steps w (.whilePos 64 body) m u (17*left+3) ∧
        SameOutside scanWrites m u ∧ Cursor d u d.length := by
  intro left
  induction left with
  | zero =>
    intro i eq m c
    have idx : i = d.length := by omega
    subst i
    have word : bits (m 64) ≤ (w.env 0).width := by
      simp [c.left, show bits (0 : ℤ) = 0 from rfl]
    have frame := (SameOutside.refl scanWrites m).update (show ctl ∈ scanWrites by simp [scanWrites]) 1
    refine ⟨_, Steps.whileDone (by simp [c.left]) r.control word, frame, scan_keeps r c.input frame,
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Finsupp.update_apply, show ctl = 256 from rfl, c.numerator, c.denominator,
      c.basis, c.digit, c.left]
  | succ left ih =>
    intro i eq m c
    have pos : 0 < m 64 := by rw [c.left]; omega
    have word : bits (m 64) ≤ (w.env 0).width := by
      rw [c.left]
      exact r.bounded (by have := r.digitEnd; omega)
    obtain ⟨u, step, frame, next⟩ := advance (by omega) c r width hp
    obtain ⟨v, rest, keep, out⟩ := ih (i+1) (by omega) _ next
    have path := Steps.whileMore (r := (64 : Fin 256)) pos r.control word step rest
    exact ⟨v, by rwa [show 17*(left+1)+3 = 1+14+2+(17*left+3) by rw [Nat.mul_succ]; omega],
      frame.trans keep, out⟩

theorem scan_run {d : Data} {w : Window} {m : Memory} {K : ℕ}
    (entry : Reads d m) (r : Room d w) (width : Widths d w K) (hp : 0 < d.p) :
    ∃ u, Steps w scan m u (17*d.length+8) ∧
      SameOutside scanWrites m u ∧ Cursor d u d.length := by
  obtain ⟨path, frame, ready⟩ := init_run entry r
  obtain ⟨u, loopPath, same, out⟩ := loop r width hp d.length 0 (by simp) _ ready
  refine ⟨u, ?_, frame.trans same, out⟩
  rw [scan, show 17*d.length+8 = 5+(17*d.length+3) by omega]
  exact path.seq loopPath

def prepareFraction : Ops := [.add 20 58 10, .mul 21 59 6]
def code : Text := .seq scan (.seq (block prepareFraction) Arithmetic.normalize)
def writes : Finset ℕ := scanWrites ∪ ({20,21} ∪ Arithmetic.normalizationWrites)

private theorem prepareFraction_run {d : Data} {w : Window} {m : Memory} {K : ℕ}
    (c : Cursor d m d.length) (r : Room d w) (width : Widths d w K) (hp : 0 < d.p) :
    let u := evalBlock prepareFraction m
    Steps w (block prepareFraction) m u 2 ∧ SameOutside writes m u ∧
      u 20 = (d.raw d.length).1 ∧ u 21 = ((d.raw d.length).2*d.p : ℕ) := by
  have nw : bits (d.raw d.length).1 ≤ (w.env 0).width :=
    (Nat.size_le_size width.numerator).trans width.final
  have dw : addressBits (d.raw d.length).2 ≤ (w.env 0).width :=
    (Nat.size_le_size ((Nat.le_mul_of_pos_right _ hp).trans width.denominator)).trans width.final
  have safe : safeBlock w prepareFraction m := by
    simp [prepareFraction, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, c.numerator, c.denominator, c.input.modulus,
      c.input.zero, nw, dw, width.prime, show bits (0 : ℤ) = 0 from rfl]
    have := r.control
    change 256 < _ at this
    omega
  have touched : writesIn writes prepareFraction m := by
    simp [writesIn, writes, prepareFraction, Named.Op.lower, bank, Op.writeAddress]
  refine ⟨Steps.block _ safe, evalBlock_frame touched, ?_, ?_⟩
  all_goals simp [prepareFraction, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    c.numerator, c.denominator, c.input.modulus, c.input.zero]

/-- The exact replacement entry for this row is written as a canonical pair. -/
theorem run {d : Data} {w : Window} {m : Memory} {K : ℕ}
    (entry : Reads d m) (r : Room d w) (width : Widths d w K) (hp : 0 < d.p) :
    ∃ u k, Steps w code m u k ∧
      k ≤ 17*d.length+34+30*(d.raw d.length).1.natAbs.size ∧ SameOutside writes m u ∧
      u 22 = (d.value d.length / (d.p : ℚ)).num ∧
      u 23 = ((d.value d.length / (d.p : ℚ)).den : ℤ) := by
  obtain ⟨v, scanPath, scanFrame, cursor⟩ := scan_run entry r width hp
  obtain ⟨sealPath, sealFrame, vn, vd⟩ := prepareFraction_run cursor r width hp
  have denPos := Nat.mul_pos (d.den_pos d.length) hp
  obtain ⟨u,k,normPath,count,frame,un,ud⟩ := Arithmetic.normalize_run _ _ K denPos vn vd
    width.numerator width.denominator r.control width.final
  have output : Rat.normalize (d.raw d.length).1 ((d.raw d.length).2*d.p) denPos.ne' =
      d.value d.length / (d.p : ℚ) := by
    simp [Data.value, Rat.normalize_eq_mkRat, Rat.mkRat_eq_div, div_div]
  refine ⟨u, _, scanPath.seq (sealPath.seq normPath), ?_, ?_, output ▸ un, output ▸ ud⟩
  · omega
  · exact (scanFrame.mono Finset.subset_union_left).trans
      (sealFrame.trans (frame.mono (Finset.subset_union_right.trans Finset.subset_union_right)))

end LinftySVP.Layered.Main.Impl.Gamma.Row
