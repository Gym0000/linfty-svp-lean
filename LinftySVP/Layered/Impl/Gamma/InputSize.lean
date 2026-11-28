import LinftySVP.Layered.Impl.Gamma.Packet
import LinftySVP.Layered.Impl.Gamma.Scalar
import LinftySVP.Preprocessing.Encoding

/-! Reconstruct the public tagged encoding length by reading the canonical
fraction words of the actual Gamma input packet. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.InputSize

open Algorithm Structured Model Kit
open FasterSVP.GDD26 (encMat encNat encRat encVec)
open scoped BigOperators

def fractionWords {n : ℕ} (B : RationalBasis n) : List ℤ :=
  (List.ofFn (fun i => wordsV (B i))).flatten

def sumBits (xs : List ℤ) : ℕ := (xs.map bits).sum

theorem input_split {n : ℕ} (B : RationalBasis n) (p : ℕ) :
    inputWords B p = (n : ℤ) :: (fractionWords B ++ [(p : ℤ)]) := rfl

theorem fraction_length {n : ℕ} (B : RationalBasis n) :
    (fractionWords B).length = 2*n*n := by
  have eq := input_length B 0
  rw [input_split] at eq
  simp at eq
  omega

theorem size_eq {n : ℕ} (B : RationalBasis n) :
    inputSize B = 4*n.size + 2 + 3*(n*n) + 2*sumBits (fractionWords B) := by
  rw [show inputSize B = (encMat B).length from rfl]
  simp only [encMat, encVec, List.length_append, List.length_flatten, List.map_ofFn,
    Function.comp_def, List.sum_ofFn, Preprocessing.Encoding.encRat_length]
  have lengthNat : (encNat n).length = 2*n.size+1 := by
    rw [Preprocessing.NatEncoding.encNat_length, Nat.size_eq_bits_len]
  rw [lengthNat]
  have sumVec (v : Vec n) : sumBits (wordsV v) =
      ∑ i, ((v i).num.natAbs.size + (v i).den.size) := by
    simp [sumBits, wordsV, List.map_flatten, wordsQ, bits,
      List.sum_ofFn, Function.comp_def]
    rfl
  have sumMat : sumBits (fractionWords B) =
      ∑ i, ∑ j, ((B i j).num.natAbs.size + (B i j).den.size) := by
    conv_lhs => unfold sumBits fractionWords
    simp only [List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    exact Finset.sum_congr rfl (fun i _ => sumVec (B i))
  rw [sumMat]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

theorem operand_le {xs : List ℤ} {x : ℤ} (hx : x ∈ xs) : bits x ≤ sumBits xs :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) (bits x) (List.mem_map_of_mem hx)

theorem addressWord (w : Window) {a : ℕ} (ha : a ≤ w.hi) : bits (a : ℤ) ≤ (w.env 0).width := by
  have h := Nat.size_le_size ha
  change a.size ≤ w.width + (max w.hi 0).size + 2
  rw [max_eq_left (Nat.zero_le _)]
  omega

def writes : Finset ℕ := Finset.Icc 69 77 ∪ {ctl}
private def scanWrites : Finset ℕ := {70,72,76,77,ctl}

private theorem reg_kept {m u : Memory} (h : SameOutside writes m u) {r : ℕ}
    (hr : r < 69) : u r = m r := h _ (by simp [writes, show ctl = 256 from rfl]; omega)

private theorem data_kept {m u : Memory} (h : SameOutside writes m u) {r : ℕ}
    (hr : 257 < r) : u r = m r := h _ (by simp [writes, show ctl = 256 from rfl]; omega)

private def loadWord : Ops := [.load 70 76]
private def loadWrites : Finset ℕ := {70}
private def negate : Ops := [.sub 70 10 70]
private def signWrites : Finset ℕ := {70,ctl}
private def absolute : Text := .ifPos 70 .skip (block negate)

private def advance : Ops := [.add 76 76 9, .sub 77 77 9]
private def advanceWrites : Finset ℕ := {76,77}
private def scanBody : Text :=
  .seq (block loadWord) (.seq absolute (.seq Range.bitCount (block advance)))
private def scan : Text := .whilePos 77 scanBody

private theorem bitWrites_subset : Range.bitWrites ⊆ writes := by decide

local macro "ram_words" : tactic => `(tactic|
  simp [safeBlock, safeOp, writesIn, evalBlock, Named.Op.lower, bank, Op.instruction,
    Op.writeAddress, Op.eval, memoryAddresses, operands, Finsupp.update_apply, writes,
    show ctl = 256 from rfl, *] <;> omega)

private theorem absolute_run {w : Window} {b : ℕ} {m : Memory} {x : ℤ}
    (room : 256 < w.hi) (z : m 10 = 0) (val : m 70 = x)
    (xw : bits x ≤ (w.env 0).width) :
    ∃ u k, Charge.Steps w b absolute m u k ∧ k ≤ 4 ∧ SameOutside signWrites m u ∧
      u 70 = (x.natAbs : ℤ) := by
  by_cases pos : 0 < x
  · refine ⟨m, 1, Charge.Steps.ifTrue (r := (70 : Fin 256)) (val ▸ pos) room
      (val ▸ xw) (Charge.Steps.skip w b m), by decide, SameOutside.refl _ _, ?_⟩
    exact val.trans (Int.ofNat_natAbs_of_nonneg pos.le).symm
  · have wz : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
    have safe : safeBlock w negate m := by unfold negate; ram_words
    have owns : writesIn signWrites negate m := by unfold negate signWrites; ram_words
    refine ⟨_, 4, Charge.Steps.ifFalse (r := (70 : Fin 256)) (val ▸ pos) room
      (val ▸ xw) (Charge.Steps.block negate safe (by simp [negate,Charge.smallBlock,Charge.arithmeticFits,Named.Op.lower,Op.instruction])), le_rfl, (evalBlock_frame owns).update (by decide) 1, ?_⟩
    simp [negate, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, z, val,
      show ctl = 256 from rfl, Int.ofNat_natAbs_of_nonpos (le_of_not_gt pos)]

private theorem load_run {w : Window} {b : ℕ} {m : Memory} {ptr : ℕ} {x : ℤ}
    (lo : 257 < ptr) (hi : ptr < w.hi) (addr : m 76 = ptr) (val : m ptr = x)
    (xw : bits x ≤ (w.env 0).width) :
    let u := evalBlock loadWord m
    Charge.Steps w b (block loadWord) m u 1 ∧ SameOutside loadWrites m u ∧ u 70 = x := by
  have word : addressBits ptr ≤ (w.env 0).width := addressWord w hi.le
  have safe : safeBlock w loadWord m := by unfold loadWord; ram_words
  have owns : writesIn loadWrites loadWord m := by unfold loadWord loadWrites; ram_words
  exact ⟨Charge.Steps.block loadWord safe (by simp [loadWord,Charge.smallBlock,Charge.arithmeticFits,Named.Op.lower,Op.instruction]), evalBlock_frame owns, by unfold loadWord; ram_words⟩

private theorem advance_run {w : Window} {b : ℕ} {m : Memory} {ptr left : ℕ}
    (hi : ptr < w.hi) (room : 256 < w.hi) (hw : addressBits (left+1) ≤ (w.env 0).width)
    (one : m 9 = 1) (addr : m 76 = ptr) (left' : m 77 = ((left+1 : ℕ) : ℤ)) :
    let u := evalBlock advance m
    Charge.Steps w b (block advance) m u 2 ∧ SameOutside advanceWrites m u ∧
      u 76 = ((ptr+1 : ℕ) : ℤ) ∧ u 77 = (left : ℤ) := by
  have aw : addressBits ptr ≤ (w.env 0).width := addressWord w hi.le
  have ow : bits (1 : ℤ) ≤ (w.env 0).width := addressWord w (a := 1) (by omega)
  have cast : bits ((left : ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast hw
  have safe : safeBlock w advance m := by unfold advance; ram_words
  have owns : writesIn advanceWrites advance m := by unfold advance advanceWrites; ram_words
  refine ⟨Charge.Steps.block advance safe (by simp [advance,Charge.smallBlock,Charge.arithmeticFits,Named.Op.lower,Op.instruction]), evalBlock_frame owns, ?_, ?_⟩
  all_goals unfold advance; ram_words

private structure Cursor (m : Memory) (ptr acc : ℕ) (xs : List ℤ) : Prop where
  addr : m 76 = ptr
  left : m 77 = xs.length
  count : m 72 = acc
  two : m 73 = 2
  one : m 9 = 1
  zero : m 10 = 0
  read : ∀ i (hi : i < xs.length), m (ptr+i) = xs[i]

private theorem scan_run {w : Window} {b : ℕ} (fit : b ≤ (w.env 0).width) (twoBits : 2 ≤ b)
    (xs : List ℤ) :
    ∀ {m : Memory} {ptr c : ℕ}, Cursor m ptr c xs → 257 < ptr → ptr+xs.length ≤ w.hi →
      c+sumBits xs ≤ b →
      ∃ u k, Charge.Steps w b scan m u k ∧ k ≤ 5*sumBits xs+17*xs.length+3 ∧
        SameOutside scanWrites m u ∧ u 72 = ((c+sumBits xs : ℕ) : ℤ) := by
  induction xs with
  | nil =>
    intro m ptr c cur lo hi _
    have room : ctl < w.hi := by simp only [show ctl = 256 from rfl, List.length_nil] at *; omega
    have h : m 77 = 0 := cur.left
    have width : bits (m 77) ≤ (w.env 0).width := by rw [h]; exact Nat.zero_le _
    exact ⟨_, 3, Charge.Steps.whileDone (by simp [h]) room width, by simp [sumBits],
      (SameOutside.refl _ _).update (by decide : ctl ∈ scanWrites) 1, by
        simp [Finsupp.update_apply, show ctl = 256 from rfl, cur.count, sumBits]⟩
  | cons x xs ih =>
    intro m ptr c cur lo hi width
    have room : ctl < w.hi := by change 256 < w.hi; simp only [List.length_cons] at hi; omega
    have nextHi : ptr+1+xs.length ≤ w.hi := by simp only [List.length_cons] at hi; omega
    have prev : m 77 = ((xs.length+1 : ℕ) : ℤ) := cur.left
    have word : bits x ≤ b :=
      ((operand_le (xs := x::xs) (by simp)).trans (Nat.le_add_left ..)).trans width
    have count : addressBits (c+x.natAbs.size) ≤ b := by
      apply (Nat.size_le.mpr Nat.lt_two_pow_self).trans
        (Nat.le_trans ?_ width)
      change c + bits x ≤ c + sumBits (x::xs)
      simp [sumBits]
    have eq : c+x.natAbs.size+sumBits xs = c+sumBits (x::xs) := by
      simp [sumBits, bits, FasterSVP.RAM.bits, Nat.add_assoc]
    have leftw : addressBits (xs.length+1) ≤ (w.env 0).width := addressWord w (by omega)
    let t := evalBlock loadWord m
    have hx := cur.read 0 (by simp)
    change m (ptr+0) = x at hx
    rw [Nat.add_zero] at hx
    obtain ⟨load, fm, v⟩ := load_run (b := b) lo (by omega) cur.addr hx (word.trans fit)
    obtain ⟨r,j,sgn,jbound,fr,r70⟩ := absolute_run (b := b) (m := t) room
      ((fm _ (by decide)).trans cur.zero) v (word.trans fit)
    have f : SameOutside scanWrites m r :=
      (fm.mono (by decide : loadWrites ⊆ scanWrites)).trans (fr.mono (by decide : signWrites ⊆ scanWrites))
    have ac : r 72 = c := (fr _ (by decide)).trans ((fm _ (by decide)).trans cur.count)
    have two : r 73 = 2 := (fr _ (by decide)).trans ((fm _ (by decide)).trans cur.two)
    obtain ⟨u, bitsPath, uFrame, _, total⟩ := Scalar.bitCount x.natAbs c r70 ac
      ((f _ (by decide)).trans cur.one) two room twoBits fit word count
    have fk := f.trans (uFrame.mono (by decide : Range.bitWrites ⊆ scanWrites))
    have addrU : u 76 = ptr := (uFrame _ (by decide)).trans
      ((fr _ (by decide)).trans ((fm _ (by decide)).trans cur.addr))
    have leftU : u 77 = ((xs.length+1 : ℕ) : ℤ) := (uFrame _ (by decide)).trans
      ((fr _ (by decide)).trans ((fm _ (by decide)).trans prev))
    obtain ⟨inc, incKeep, addr', left'⟩ := advance_run (b := b) (by omega) room leftw
      ((fk _ (by decide)).trans cur.one) addrU leftU
    let v := (evalBlock advance u).update ctl 1
    have frame := (fk.trans (incKeep.mono (by decide : advanceWrites ⊆ scanWrites))).update (by decide : ctl ∈ scanWrites) 1
    have next : Cursor v (ptr+1) (c+x.natAbs.size) xs := by
      refine ⟨?_,?_,?_,?_,(frame _ (by decide)).trans cur.one,
        (frame _ (by decide)).trans cur.zero,?_⟩
      · simpa [v, Finsupp.update_apply, show ctl = 256 from rfl] using addr'
      · simpa [v, Finsupp.update_apply, show ctl = 256 from rfl] using left'
      · simpa [v, Finsupp.update_apply, show ctl = 256 from rfl, incKeep 72 (by decide : 72 ∉ advanceWrites)]
          using total
      · simpa [v, Finsupp.update_apply, show ctl = 256 from rfl, incKeep 73 (by decide : 73 ∉ advanceWrites),
          uFrame 73 (by decide : 73 ∉ Range.bitWrites)] using two
      · intro i hi
        rw [data_kept (frame.mono (by decide : scanWrites ⊆ writes)) (by omega),
          show ptr+1+i = ptr+(i+1) by omega]
        exact cur.read (i+1) (by simp; omega)
    obtain ⟨last,k,path,bound,outFrame,out⟩ := ih next (by omega) nextHi (eq ▸ width)
    have pos : 0 < m 77 := by rw [prev]; positivity
    refine ⟨last, _, Charge.Steps.whileMore pos room (prev ▸ leftw)
      (load.seq (sgn.seq (bitsPath.seq inc))) path, ?_, frame.trans outFrame, eq ▸ out⟩
    simp only [List.length_cons, sumBits, List.map_cons, List.sum_cons] at *
    change 1 + (1 + (j + ((5*x.natAbs.size+3) + 2))) + 2 + k ≤
      5*(x.natAbs.size+(List.map bits xs).sum)+17*(xs.length+1)+3
    omega

private def init : Ops :=
  [.const 73 2, .const 72 0, .add 70 5 10, .add 76 0 73, .sub 77 8 73]

private def twice : Ops := [.add 72 72 72]

private def finish : Ops :=
  [.mul 69 5 5, .const 70 3, .mul 69 69 70, .add 69 69 73, .add 72 72 72, .add 69 69 72]

/-- Store the exact binary input length in register 69. The payload, the
original length, and the header's dimension and modulus remain available. -/
def code : Text :=
  .seq (block init) (.seq Range.bitCount (.seq (block twice) (.seq scan (block finish))))

private theorem finish_run {a : Input} {w : Window} {m : Memory} {b : ℕ}
    (room : 256 < w.hi) (width : a.S+2 ≤ b) (fit : b ≤ (w.env 0).width) (dim : m 5 = a.n)
    (two : m 73 = 2) (count : m 72 = ((2*a.n.size+sumBits (fractionWords a.B) : ℕ) : ℤ)) :
    let u := evalBlock finish m
    Charge.Steps w b (block finish) m u 6 ∧ SameOutside writes m u ∧ u 69 = a.S := by
  let n := a.n
  let c := 2*n.size+sumBits (fractionWords a.B)
  have eq : a.S = 2+3*(n*n)+2*c := by
    change inputSize a.B = _
    rw [size_eq a.B]
    dsimp [n,c]
    omega
  have hn : n ≤ a.S := by
    have sq : n ≤ n*n := by simpa [pow_two] using Nat.le_self_pow (by decide : 2 ≠ 0) n
    omega
  have word (j : ℕ) (h : j ≤ a.S) : bits (j : ℤ) ≤ b :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (h.trans (by omega))
  have d0 : addressBits n ≤ b := word n hn
  have d1 : bits ((n : ℤ)*(n : ℤ)) ≤ b := by
    rw [← Int.natCast_mul]
    exact word _ (by omega)
  have d2 : bits ((n : ℤ)*(n : ℤ)*3) ≤ b := by
    rw [show (n : ℤ)*n*3 = ((n*n*3 : ℕ) : ℤ) by push_cast; rfl]
    exact word _ (by omega)
  have d3 : bits ((n : ℤ)*(n : ℤ)*3+2) ≤ b := by
    rw [show (n : ℤ)*n*3+2 = ((n*n*3+2 : ℕ) : ℤ) by push_cast; rfl]
    exact word _ (by omega)
  have d4 : addressBits c ≤ b := word _ (by omega)
  have d5 : bits ((c : ℤ)+(c : ℤ)) ≤ b := by
    rw [← Int.natCast_add]
    exact word _ (by omega)
  have d6 : bits (3 : ℤ) ≤ b := by change 2 ≤ b; omega
  have d7 : bits (2 : ℤ) ≤ b := by change 2 ≤ b; omega
  change m 5 = (n : ℤ) at dim
  change m 72 = (c : ℤ) at count
  have safe : Scalar.checked w.hi b finish m := by
    unfold finish
    simp [Scalar.checked,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,dim,count,two,d0,d1,d2,d3,d4,d5,d6,d7]
    omega
  refine ⟨safe.block fit, evalBlock_frame (by (unfold finish; ram_words)), ?_⟩
  rw [eq]
  simp [finish, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, dim, count, two]
  ring

private theorem fraction_read {a : Input} {w : Window} {p : ℕ} {m : Memory}
    (packet : PacketData w (inputWords a.B p) m) (i : ℕ) (hi : i < (fractionWords a.B).length) :
    m (w.ptr+2+i) = (fractionWords a.B)[i] := by
  have eq := packet.word (i+1) (by (rw [input_split]; simp; omega))
  rw [show w.ptr+1+(i+1) = w.ptr+2+i by omega] at eq
  refine eq.trans ?_
  change (fractionWords a.B ++ [(p : ℤ)])[i]'(by simp; omega) = (fractionWords a.B)[i]
  exact List.getElem_append_left hi

theorem run {a : Input} {w : Window} {p : ℕ} {m : Memory} {b : ℕ}
    (packet : PacketData w (inputWords a.B p) m) (dim : m 5 = a.n) (one : m 9 = 1)
    (zero : m 10 = 0) (len : m 8 = (inputWords a.B p).length)
    (bSize : a.S+2 ≤ b) (fit : b ≤ (w.env 0).width) :
    ∃ u k, Charge.Steps w b code m u k ∧ k ≤ 20*a.S+30 ∧ SameOutside writes m u ∧ u 69 = a.S := by
  let n := a.n
  let xs := fractionWords a.B
  have hl : xs.length = 2*n*n := fraction_length a.B
  have sq : n ≤ n*n := by simpa [pow_two] using Nat.le_self_pow (by decide : 2 ≠ 0) n
  have eq' : a.S = 4*n.size+2+3*(n*n)+2*sumBits xs := size_eq a.B
  have hb : n ≤ a.S := by omega
  have above := w.above
  have bounds := packet.room
  rw [input_length] at bounds len
  change w.ptr+(2*n*n+2)+1 ≤ w.hi at bounds
  rw [Nat.mul_assoc 2 n n] at bounds hl
  have room' : 256 < w.hi := by (change 256 < w.hi; omega)
  have word (i : ℕ) (h : i ≤ a.S) : addressBits i ≤ b :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (h.trans (by omega))
  have pWord : addressBits w.ptr ≤ (w.env 0).width := addressWord w (by omega)
  have lenWord : bits (2*(n : ℤ)*n+2) ≤ (w.env 0).width := by
    rw [show 2*(n : ℤ)*n+2 = ((2*n*n+2 : ℕ) : ℤ) by push_cast; rfl]
    exact addressWord w (by rw [Nat.mul_assoc]; omega)
  have constTwo : bits (2 : ℤ) ≤ (w.env 0).width := addressWord w (a := 2) (by omega)
  have constZero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have dimWidth := word n hb
  have dimBig := dimWidth.trans fit
  change m 5 = (n : ℤ) at dim
  change m 8 = ((2*n*n+2 : ℕ) : ℤ) at len
  have base := packet.base
  have safe : safeBlock w init m := by unfold init; ram_words
  let t := evalBlock init m
  have initKeep : SameOutside writes m t := evalBlock_frame (by (unfold init; ram_words))
  have a0 : t 72 = 0 := by unfold t init; ram_words
  have t2 : t 73 = 2 := by unfold t init; ram_words
  have ptr : t 76 = ((w.ptr+2 : ℕ) : ℤ) := by unfold t init; ram_words
  have left : t 77 = xs.length := by
    simp [t, init, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, len, hl]
    ring
  have countWidth : addressBits (0+n.size) ≤ b := by
    exact word _ ((by simp only [Nat.zero_add]; exact Nat.size_le.mpr Nat.lt_two_pow_self : 0+n.size ≤ n).trans hb)
  obtain ⟨v, countPath, countKeep, _, vc⟩ := Scalar.bitCount n 0 (by (unfold t init; ram_words)) a0
    ((reg_kept initKeep (by decide)).trans one) t2 room' (by omega) fit dimWidth countWidth
  have smallCount : addressBits n.size ≤ (w.env 0).width := by simpa only [Nat.zero_add] using countWidth.trans fit
  let d := evalBlock twice v
  have dupKeep : SameOutside {72} v d := evalBlock_frame (by (unfold twice; ram_words))
  have keep : SameOutside writes m d :=
    (initKeep.trans (countKeep.mono bitWrites_subset)).trans (dupKeep.mono (by decide))
  have cur : Cursor d (w.ptr+2) (2*n.size) xs := by
    refine ⟨(dupKeep _ (by decide)).trans ((countKeep _ (by decide)).trans ptr),
      (dupKeep _ (by decide)).trans ((countKeep _ (by decide)).trans left), ?_,
      (dupKeep _ (by decide)).trans ((countKeep _ (by decide)).trans t2),
      (reg_kept keep (by decide)).trans one, (reg_kept keep (by decide)).trans zero, ?_⟩
    · simp [d, twice, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, vc, two_mul]
    · intro i hi
      rw [data_kept keep (by omega)]
      exact fraction_read packet i hi
  obtain ⟨u,k,scanPath,scanCount,scanKeep,out⟩ := scan_run fit (by omega) xs cur (by omega)
    (by rw [hl]; omega) (by omega)
  have keepU := keep.trans (scanKeep.mono (by decide : scanWrites ⊆ writes))
  obtain ⟨last, keepLast, size⟩ := finish_run room' bSize fit
    ((reg_kept keepU (by decide)).trans dim) ((scanKeep _ (by decide)).trans cur.two) out
  refine ⟨_,_,(Charge.Steps.block init safe (by simp [init,Charge.smallBlock,Charge.arithmeticFits,Named.Op.lower,Op.instruction])).seq
    (countPath.seq ((Charge.Steps.block twice (by (unfold twice; ram_words)) (by
      simp [twice,Charge.smallBlock,Charge.arithmeticFits,Named.Op.lower,Op.instruction])).seq
      (scanPath.seq last))),?_,keepU.trans keepLast,size⟩
  rw [hl] at scanCount
  simp only [init, twice, List.length_cons, List.length_nil]
  omega

end LinftySVP.Layered.Main.Impl.Gamma.InputSize
