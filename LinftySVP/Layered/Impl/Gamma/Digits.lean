import LinftySVP.Layered.Impl.Kit

/-! Fixed base-p decoding, retaining the rank and storing the little-endian
digits in a caller-selected interval. -/

namespace LinftySVP.Layered.Main.Impl.Gamma

open Algorithm Structured Kit Model

def digits (n p x : ℕ) : Fin n → ℕ := fun i => digit p x i.val

namespace Digits

def init : Ops := [.add 48 5 10, .add 49 7 10, .add 50 15 10]
def body : Ops :=
  [.emod 51 49 6, .store 50 51, .ediv 49 49 6, .add 50 50 9, .sub 48 48 9]

def code : Text := .seq (block init) (.whilePos 48 (block body))

def writes (base n : ℕ) : Finset ℕ := insert ctl
  (Finset.Icc 48 51 ∪ Finset.Ico base (base+n))

structure Cursor (m : Memory) (n p x base i : ℕ) : Prop where
  radix : m 6 = p
  one : m 9 = 1
  left : m 48 = ((n-i : ℕ) : ℤ)
  quot : m 49 = ((x/p^i : ℕ) : ℤ)
  addr : m 50 = ((base+i : ℕ) : ℤ)
  store : ∀ j < i, m (base+j) = (digit p x j : ℤ)

private theorem word {w : Window} {a b : ℕ} (h : a ≤ b)
    (width : b.size ≤ (w.env 0).width) : addressBits a ≤ (w.env 0).width :=
  (Nat.size_le_size h).trans width

private theorem hiWord (w : Window) : w.hi.size ≤ (w.env 0).width := by
  change w.hi.size ≤ w.width + (max w.hi 0).size + 2
  simp
  omega

private theorem step {w : Window} {m : Memory} {n p x base i : ℕ}
    (c : Cursor m n p x base i) (hp : 0 < p) (hi : i < n)
    (above : 256 < base) (room : base+n ≤ w.hi)
    (pWidth : p.size ≤ (w.env 0).width) (xWidth : x.size ≤ (w.env 0).width) :
    let u := evalBlock body m
    Steps w (block body) m u 5 ∧
      SameOutside (writes base n) m (u.update ctl 1) ∧
      Cursor (u.update ctl 1) n p x base (i+1) := by
  let dst := base+i
  let q := x/p^i
  let d := q%p
  have addr : m 50 = (dst : ℤ) := c.addr
  have quotient : m 49 = (q : ℤ) := c.quot
  have remWidth : addressBits d ≤ (w.env 0).width :=
    word (Nat.mod_lt q hp).le pWidth
  have quotWidth : addressBits q ≤ (w.env 0).width := word (Nat.div_le_self ..) xWidth
  have dstWidth : addressBits dst ≤ (w.env 0).width := word (by dsimp [dst]; omega) (hiWord w)
  have leftWidth : addressBits (n-i) ≤ (w.env 0).width := word (by omega) (hiWord w)
  have oneWidth : bits (1 : ℤ) ≤ (w.env 0).width := word (by omega) (hiWord w)
  have pBits : addressBits p ≤ (w.env 0).width := pWidth
  have far (r : ℕ) (hr : r ≤ 256) : r ≠ dst ∧ dst ≠ r := by dsimp [dst]; omega
  have dw : (q : ℤ) % (p : ℤ) = (d : ℤ) := (Int.natCast_emod q p).symm
  have nq : (q : ℤ) / (p : ℤ) = ((x / p^(i+1) : ℕ) : ℤ) := by
    rw [← Int.natCast_ediv]
    change ((x/p^i/p : ℕ) : ℤ) = _
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have nd : (dst : ℤ)+1 = ((base+(i+1) : ℕ) : ℤ) := by simp [dst, add_assoc]
  have castAddress : ((base : ℤ)+i).toNat = base+i := by omega
  have nl : ((n-i : ℕ) : ℤ)-1 = ((n-(i+1) : ℕ) : ℤ) := by omega
  have safe : safeBlock w body m := by
    simp [body, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, c.radix, c.one, c.left, addr,
      quotient, far, dw, pBits, remWidth, quotWidth, dstWidth, leftWidth, oneWidth]
    all_goals dsimp [dst] at *
    all_goals omega
  have touched : writesIn (writes base n) body m := by
    simp [body, writesIn, writes, Named.Op.lower, bank, Op.writeAddress, Op.eval,
      Finsupp.update_apply, addr, dst]
    omega
  refine ⟨Steps.block _ safe, (evalBlock_frame touched).update (Finset.mem_insert_self ..) _, ?_⟩
  constructor
  · simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      c.radix, addr, far, show ctl = 256 from rfl]
  · simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      c.one, addr, far, show ctl = 256 from rfl]
  · simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      c.one, c.left, addr, far, nl, show ctl = 256 from rfl]
  · simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      c.radix, quotient, addr, far, nq, show ctl = 256 from rfl]
  · simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      c.one, addr, far, nd, show ctl = 256 from rfl]
  · intro j hj
    have distant (r : ℕ) (hr : r ≤ 256) : base+j ≠ r := by omega
    by_cases h : j = i
    · subst j
      simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
        c.radix, quotient, addr, far, dst, castAddress, show ctl = 256 from rfl, q, digit]
    · have notDst : base+j ≠ dst := by dsimp [dst]; omega
      simpa [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
        c.radix, quotient, addr, far, notDst, distant, show ctl = 256 from rfl]
        using c.store j (by omega)

private theorem loop {w : Window} {n p x base : ℕ} (hp : 0 < p)
    (above : 256 < base) (room : base+n ≤ w.hi)
    (pWidth : p.size ≤ (w.env 0).width) (xWidth : x.size ≤ (w.env 0).width) :
    ∀ left i, i+left = n → ∀ m, Cursor m n p x base i →
      ∃ u, Steps w (.whilePos 48 (block body)) m u (8*left+3) ∧
        SameOutside (writes base n) m u ∧ Cursor u n p x base n := by
  intro left
  induction left with
  | zero =>
    intro i eq m c
    have hi : i = n := by omega
    subst i
    have cw : bits (m 48) ≤ (w.env 0).width := by simp [c.left, bits, FasterSVP.RAM.bits]
    refine ⟨_, Steps.whileDone (by simp [c.left]) (by change 256 < w.hi; omega) cw,
      (SameOutside.refl _ _).update (Finset.mem_insert_self ..) _, ?_⟩
    constructor
    all_goals simp [Finsupp.update_apply, show ctl = 256 from rfl, c.radix, c.one,
      c.left, c.quot, c.addr]
    intro j hj
    simpa [Finsupp.update_apply, show ctl = 256 from rfl, show base+j ≠ 256 by omega] using c.store j hj
  | succ left ih =>
    intro i eq m c
    have pos : 0 < m 48 := by rw [c.left]; omega
    have cw : bits (m 48) ≤ (w.env 0).width := by
      rw [c.left]
      exact word (by omega) (hiWord w)
    obtain ⟨part, same, next⟩ := step c hp (by omega) above room pWidth xWidth
    obtain ⟨u, rest, frame, result⟩ := ih (i+1) (by omega) _ next
    have path := Steps.whileMore (r := (48 : Fin 256)) pos
      (show ctl < w.hi from by change 256 < w.hi; omega) cw part rest
    exact ⟨u, by rwa [show 8*(left+1)+3 = 1+5+2+(8*left+3) by rw [Nat.mul_succ]; omega],
      same.trans frame, result⟩

/-- The modulus is in 6, the positive sample rank in 7 and the destination
in 15. The loop initializes every output digit, including leading zeros. -/
theorem run {w : Window} {m : Memory} {n p x base : ℕ} (hp : 0 < p)
    (above : 256 < base) (room : base+n ≤ w.hi)
    (pWidth : p.size ≤ (w.env 0).width) (xWidth : x.size ≤ (w.env 0).width)
    (dim : m 5 = n) (radix : m 6 = p) (rank : m 7 = x)
    (one : m 9 = 1) (zero : m 10 = 0) (dst : m 15 = base) :
    ∃ u, Steps w code m u (8*n+6) ∧ SameOutside (writes base n) m u ∧
      ∀ i : Fin n, u (base+i.val) = (digits n p x i : ℤ) := by
  let v := evalBlock init m
  have nWidth : addressBits n ≤ (w.env 0).width := word (by omega) (hiWord w)
  have bWidth : addressBits base ≤ (w.env 0).width := word (by omega) (hiWord w)
  have xBits : addressBits x ≤ (w.env 0).width := xWidth
  have safe : safeBlock w init m := by
    simp [init, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, dim, rank, zero, dst, nWidth, xBits, bWidth,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  have touched : writesIn (writes base n) init m := by
    simp [init, writes, writesIn, Named.Op.lower, bank, Op.writeAddress]
  have ready : Cursor v n p x base 0 := by
    constructor
    all_goals simp [v, evalBlock, init, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      dim, radix, rank, one, zero, dst]
  obtain ⟨u, rest, same, out⟩ := loop hp above room pWidth xWidth n 0 (by simp) v ready
  refine ⟨u, ?_, (evalBlock_frame touched).trans same, fun j => out.store j j.isLt⟩
  rw [code, show 8*n+6 = init.length + (8*n+3) by simp [init]; omega]
  exact (Steps.block init safe).seq rest

end Digits
end LinftySVP.Layered.Main.Impl.Gamma
