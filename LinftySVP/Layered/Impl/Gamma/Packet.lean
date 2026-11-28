import LinftySVP.Layered.Impl.Kit

/-! The physical input header and the bounded sampler's timeout return. -/

namespace LinftySVP.Layered.Main.Impl.Gamma

open Algorithm Structured Kit Model

def inputWords {n : ℕ} (B : RationalBasis n) (p : ℕ) : List ℤ :=
  wordsB B ++ [(p : ℤ)]

theorem input_length {n : ℕ} (B : RationalBasis n) (p : ℕ) :
    (inputWords B p).length = 2 * n * n + 2 := by
  have hv (v : Vec n) : (wordsV v).length = 2*n := by
    simp [wordsV, wordsQ, List.length_flatten, List.map_ofFn, Function.comp_def, Nat.mul_comm]
  simp [inputWords, wordsB, List.length_flatten, List.map_ofFn, Function.comp_def, hv,
    Nat.mul_comm n (2*n), Nat.add_assoc]

/-- The digits start immediately after the largest successful packet.
Four more words suffice for the sampler's three inputs and one output. -/
def scratchStart (w : Window) (n : ℕ) := w.ptr+3+n+(1+2*n*n)

theorem scratch_fits {a : Input} {w : Window} {p : ℕ}
    (h : sized w a (Request.gamma p : Request a .gamma).levels (inputWords a.B p)) :
    scratchStart w a.n+a.n+4 ≤ w.hi := by
  have pad : 2*a.n+5 ≤ packetPadding a.n a.S := by
    unfold packetPadding
    omega
  have room := pad.trans ((Nat.le_add_left ..).trans (packet_capacity a.n a.S))
  have fits := h.1
  change w.ptr+(inputWords a.B p).length+1+2*page a.n a.S ≤ w.hi at fits
  rw [input_length] at fits
  unfold scratchStart
  omega

private theorem headWord {n : ℕ} (B : RationalBasis n) (p : ℕ) :
    (inputWords B p)[0]'(by rw [input_length]; omega) = (n : ℤ) := by
  simp [inputWords, wordsB]

private theorem lastWord {n : ℕ} (B : RationalBasis n) (p : ℕ) :
    (inputWords B p)[(inputWords B p).length-1]'(by rw [input_length]; omega) = (p : ℤ) := by
  simp [inputWords]

private theorem small_word {w : Window} {x : ℕ} (h : x ≤ w.hi) :
    bits (x : ℤ) ≤ (w.env 0).width := by
  change x.size ≤ w.width + (max w.hi 0).size + 2
  have := Nat.size_le_size h
  simp at *
  omega

private theorem register_room {w : Window} {len : ℕ} (h : w.ptr+len+1 ≤ w.hi) :
    257 < w.hi :=
  w.above.trans_le (by omega)

/-- Load the dimension and modulus into registers 5 and 6. Keep the original
packet length in 8 and initialize one and zero in 9 and 10. -/
def headerOps : Kit.Ops :=
  [.const 9 1, .const 10 0, .add 3 0 9, .load 5 3,
    .load 8 0, .add 3 0 8, .load 6 3]

theorem header_run {a : Input} {w : Window} {p : ℕ} {m : Memory}
    (data : PacketData w (inputWords a.B p) m)
    (width : ∀ z ∈ inputWords a.B p, bits z ≤ (w.env 0).width) :
    let u := evalBlock headerOps m
    Steps w (block headerOps) m u 7 ∧ SameOutside (Finset.Icc 3 10) m u ∧
      u 5 = a.n ∧ u 6 = p ∧ u 8 = (inputWords a.B p).length ∧ u 9 = 1 ∧ u 10 = 0 := by
  let len := (inputWords a.B p).length
  have length : 0 < len := by simp [len, input_length]
  have room : w.ptr+len+1 ≤ w.hi := data.room
  have regs := register_room room
  have ba := data.base
  have mh : m (w.ptr+1) = (a.n : ℤ) := by
    simpa only [Nat.add_zero, headWord] using data.word 0 length
  have mp : m (w.ptr+len) = (p : ℤ) := by
    have addr : w.ptr+1+(len-1) = w.ptr+len := by omega
    rw [← addr]
    exact (data.word (len-1) (by omega)).trans (lastWord a.B p)
  have wn : addressBits a.n ≤ (w.env 0).width := width (a.n : ℤ) (by simp [inputWords, wordsB])
  have wp : addressBits p ≤ (w.env 0).width := width (p : ℤ) (by simp [inputWords])
  have wl : addressBits len ≤ (w.env 0).width := small_word (x := len) (by omega)
  have wone : bits (1 : ℤ) ≤ (w.env 0).width := small_word (x := 1) (by omega)
  have ws : addressBits w.ptr ≤ (w.env 0).width := small_word (x := w.ptr) (by omega)
  have wnext : bits ((w.ptr : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+1 = (w.ptr+1 : ℕ) by simp]
    exact small_word (by omega)
  have wt : bits ((w.ptr : ℤ)+len) ≤ (w.env 0).width := by
    rw [← Int.natCast_add]
    exact small_word (by omega)
  have next : ((w.ptr : ℤ)+1).toNat = w.ptr+1 := by omega
  have last : ((w.ptr : ℤ)+len).toNat = w.ptr+len := by omega
  have noReg (r : ℕ) (hr : r ≤ 10) : w.ptr ≠ r ∧ w.ptr+1 ≠ r ∧ w.ptr+len ≠ r := by
    have := w.above
    omega
  have clean : safeBlock w headerOps m := by
    simp [headerOps, safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction,
      memoryAddresses, operands, Finsupp.update_apply, ba,
      next, last, noReg, mh, mp, show m w.ptr = (len : ℤ) from data.head, wn, wp, wl, wone, ws,
      wnext, wt, show bits (0 : ℤ) = 0 from rfl]
    all_goals omega
  have touched : writesIn (Finset.Icc 3 10) headerOps m := by
    simp [headerOps, writesIn, Named.Op.lower, bank, Op.writeAddress]
  refine ⟨Steps.block _ clean, evalBlock_frame touched, ?_⟩
  simp [headerOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    ba, next, last, noReg, mh, mp, show m w.ptr = (len : ℤ) from data.head, len]

/-- The error tag is `-(Stop.random.ctorIdx+1) = -3`. Shortening the packet
returns the discarded suffix to its own pool. -/
def timeoutOps : Kit.Ops :=
  [.const 3 1, .store 0 3, .add 4 0 3, .const 5 (-3), .store 4 5,
    .add 4 4 3, .store 1 4]

theorem timeout_run {w : Window} {xs : List ℤ} {m : Memory}
    (data : PacketData w xs m) (nonempty : 0 < xs.length) :
    let u := evalBlock timeoutOps m
    Steps w (block timeoutOps) m u 7 ∧ SameOutside (footprint w) m u ∧
      PacketData w [-3] u := by
  have room := data.room
  have regs := register_room room
  have start := w.above
  have ba := data.base
  have br := data.brkReg
  have zero : (w.ptr : ℤ).toNat = w.ptr := Int.toNat_natCast _
  have wn : bits ((w.ptr : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+1 = (w.ptr+1 : ℕ) by push_cast; rfl]
    exact small_word (by omega)
  have wt : bits ((w.ptr : ℤ)+1+1) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+1+1 = (w.ptr+2 : ℕ) by push_cast; ring]
    exact small_word (by omega)
  have wp : addressBits w.ptr ≤ (w.env 0).width := small_word (w := w) (x := w.ptr) (by omega)
  have wb : bits (257 : ℤ) ≤ (w.env 0).width := small_word (w := w) (x := 257) regs.le
  have wone : bits (1 : ℤ) ≤ (w.env 0).width := small_word (w := w) (x := 1) (by omega)
  have wtag : bits (-3 : ℤ) ≤ (w.env 0).width :=
    small_word (x := 3) (by omega)
  have far (r : ℕ) (hr : r ≤ 257) : r ≠ w.ptr ∧ r ≠ w.ptr+1 := by omega
  have far' (r : ℕ) (hr : r ≤ 257) : w.ptr ≠ r ∧ w.ptr+1 ≠ r := by omega
  have safe : safeBlock w timeoutOps m := by
    simp [timeoutOps, safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction,
      memoryAddresses, operands, Finsupp.update_apply, ba, br, zero, (by omega), far, far', wn, wt,
      wp, wb, wone, wtag]
    omega
  have touched : writesIn (footprint w) timeoutOps m := by
    simp [timeoutOps, writesIn, Named.Op.lower, bank, Op.eval, Op.writeAddress,
      Finsupp.update_apply, ba, br, zero, (by omega), far, footprint]
    omega
  refine ⟨Steps.block _ safe, evalBlock_frame touched, ?_⟩
  constructor
  all_goals simp [timeoutOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    ba, br, zero, (by omega), far, data.top]
  all_goals omega

/-- Install the success tag, modulus, length and break once the digits and
basis words are already in their output positions. -/
def successOps : Kit.Ops :=
  [.store 0 84, .add 3 0 9, .store 3 10, .add 3 3 9, .store 3 6,
    .add 3 0 84, .add 3 3 9, .store 1 3]

theorem success_run {w : Window} {xs : List ℤ} {m : Memory} {p : ℕ}
    (base : m 0 = w.ptr) (breakReg : m 1 = 257) (top : m 2 = w.hi)
    (modulus : m 6 = p) (one : m 9 = 1) (zero : m 10 = 0)
    (length : m 84 = ((xs.length+2 : ℕ) : ℤ)) (room : w.ptr+xs.length+3 ≤ w.hi)
    (width : addressBits p ≤ (w.env 0).width)
    (body : ∀ i (hi : i < xs.length), m (w.ptr+3+i) = xs[i]) :
    let u := evalBlock successOps m
    Steps w (block successOps) m u 8 ∧ SameOutside (footprint w) m u ∧
      PacketData w (0 :: (p : ℤ) :: xs) u := by
  have above := w.above
  let len := xs.length+2
  have x0 : (w.ptr : ℤ).toNat = w.ptr := Int.toNat_natCast _
  have x1 : ((w.ptr : ℤ)+1).toNat = w.ptr+1 := by omega
  have x2 : ((w.ptr : ℤ)+1+1).toNat = w.ptr+2 := by omega
  have wp : addressBits w.ptr ≤ (w.env 0).width := small_word (x := w.ptr) (by omega)
  have wl' : bits ((xs.length : ℤ)+2) ≤ (w.env 0).width := by
    rw [show (xs.length : ℤ)+2 = ((xs.length+2 : ℕ) : ℤ) by simp]
    exact small_word (by omega)
  have wb : bits (257 : ℤ) ≤ (w.env 0).width := small_word (x := 257) (by omega)
  have wo : bits (1 : ℤ) ≤ (w.env 0).width := small_word (x := 1) (by omega)
  have w1 : bits ((w.ptr : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+1 = (w.ptr+1 : ℕ) by simp]
    exact small_word (by omega)
  have w2 : bits ((w.ptr : ℤ)+1+1) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+1+1 = (w.ptr+2 : ℕ) by simp; ring]
    exact small_word (by omega)
  have w3 : bits ((w.ptr : ℤ)+((xs.length : ℤ)+2)) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+((xs.length : ℤ)+2) = ((w.ptr+xs.length+2 : ℕ) : ℤ) by simp [add_assoc]]
    exact small_word (by omega)
  have w4 : bits ((w.ptr : ℤ)+((xs.length : ℤ)+2)+1) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+((xs.length : ℤ)+2)+1 = ((w.ptr+xs.length+3 : ℕ) : ℤ) by push_cast; ring]
    exact small_word (by omega)
  have far (j : ℕ) (hj : j ≤ 257) : j ≠ w.ptr ∧ j ≠ w.ptr+1 ∧ j ≠ w.ptr+2 := by omega
  have revFar (j : ℕ) (hj : j ≤ 257) : w.ptr ≠ j ∧ w.ptr+1 ≠ j ∧ w.ptr+2 ≠ j := by omega
  have safe : safeBlock w successOps m := by
    simp [successOps, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, base, breakReg, modulus, one, zero,
      length, x0,x1,x2,far,revFar,wp,wl',wb,wo,w1,w2,w3,w4,width,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  have touched : writesIn (footprint w) successOps m := by
    simp [successOps, writesIn, footprint, Named.Op.lower, bank, Op.writeAddress,
      Op.eval, Finsupp.update_apply, base, breakReg, length, one, zero, x0,x1,x2,far,revFar]
    omega
  refine ⟨Steps.block _ safe, evalBlock_frame touched, ?_⟩
  constructor
  · simp [successOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, base,
      breakReg,modulus,one,zero,length,x0,x1,x2,far,revFar]
  · simp [successOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, base,
      breakReg,modulus,one,zero,length,x0,x1,x2,far,revFar]
  · simp [successOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, base,
      breakReg,modulus,one,zero,length,x0,x1,x2,far,revFar,top]
  · simp [successOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, base,
      breakReg,modulus,one,zero,length,x0,x1,x2,far,revFar]
    ring
  · simp only [List.length_cons]
    omega
  · simp [successOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, base,
      breakReg,modulus,one,zero,length,x0,x1,x2,far,revFar]
    omega
  · intro i hi
    have stored0 : (evalBlock successOps m) (w.ptr+1) = 0 := by
      simp [successOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
        base,breakReg,modulus,one,zero,length,x0,x1,x2,far,revFar]
    have storedP : (evalBlock successOps m) (w.ptr+2) = (p : ℤ) := by
      simp [successOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
        base,breakReg,modulus,one,zero,length,x0,x1,x2,far,revFar]
    rcases i with _ | _ | i
    · simpa using stored0
    · simpa [Nat.add_assoc] using storedP
    · have ix : i < xs.length := by simpa using hi
      have same (j : ℕ) (hj : j ≤ 257) : w.ptr+3+i ≠ j := by omega
      have copied : (evalBlock successOps m) (w.ptr+3+i) = xs[i] := by
        simp [successOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, base,
          breakReg, modulus,one,zero,length,x0,x1,x2,far,revFar,same,body i ix,
          show w.ptr+3+i ≠ w.ptr by omega,show w.ptr+3+i ≠ w.ptr+1 by omega,
          show w.ptr+3+i ≠ w.ptr+2 by omega]
      have that : w.ptr+1+(i+1+1) = w.ptr+3+i := by omega
      simpa [that] using copied

end LinftySVP.Layered.Main.Impl.Gamma
