import LinftySVP.Layered.Impl.Kit

/-! C15 packs public tags in base four while reading the candidate. Only after
the last input load may publication overwrite the packet or the direct bank. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Write
open Algorithm Structured Model Kit FasterSVP.GDD26

/-- Register 1 accumulates base-four digits, register 5 is the next power of
four, and register 6 counts the number of public bits. -/
private def setup : Ops := [.const 7 1,.const 8 2,.const 9 4,.const 15 16,.const 16 6,
  .const 13 0,.load 3 0,.ediv 3 3 8,.add 4 0 7,.const 1 0,.const 5 1,.const 6 0]
private def readNum : Ops := [.load 10 4,.sub 12 13 10]
private def signedMagnitude : Text := .ifPos 12 (block [.add 10 12 13,.const 11 2]) (block [.const 11 1])
private def signWord : Ops := [.mul 11 11 5,.add 1 1 11,.mul 5 5 9,.add 6 6 7]
private def digitPair : Ops := [.emod 11 10 8,.mul 11 11 9,.add 11 11 16,.mul 11 11 5,
  .add 1 1 11,.mul 5 5 15,.add 6 6 8,.ediv 10 10 8]
private def endNat : Ops := [.add 1 1 5,.mul 5 5 9,.add 6 6 7]
private def magnitude : Text := .seq (.whilePos 10 (block digitPair)) (block endNat)
private def readDen : Ops := [.add 4 4 7,.load 10 4]
private def advance : Ops := [.add 4 4 7,.sub 3 3 7]
private def coordinate : Text := .seq (.seq (block readNum) signedMagnitude) (.seq (block signWord)
  (.seq magnitude (.seq (block readDen) (.seq magnitude (block advance)))))

private def startOutput : Ops := [.add 0 6 13,.const 11 (4^8),.ediv 2 1 11,.const 3 9,
  .const 11 8,.sub 4 6 11,.const 5 4,.const 6 1]
private def nextOutput : Ops := [.emod 7 2 5,.store 3 7,.ediv 2 2 5,.add 3 3 6,.sub 4 4 6]
private def lowDigit (r : Fin 256) : Ops := [.const r ((4:ℤ)^(r.val-1)),.ediv r 1 r,.emod r r 2]
private def restoreControl : Ops := [.const 3 256,.const 4 ((4:ℤ)^255),.ediv 4 1 4,.emod 4 4 5,.store 3 4,.const 2 4]
private def lowText : List (Fin 256) → Text
  | [] => .skip
  | r :: rs => .seq (block (lowDigit r)) (lowText rs)
private def lastTwo : Ops := [.const 2 16,.emod 1 1 2,.const 2 4,.ediv 2 1 2,.sub 1 1 2,.sub 1 1 2,.sub 1 1 2,.sub 1 1 2]
private def lowRegs : List (Fin 256) := [8,7,6,5,4,3]
/-- The last branch has already executed. Cells 3 through 8 can each be their
own temporary. After reducing register 1 modulo 16, subtract four copies of
the second digit to recover the first without another scratch cell. -/
private def finishOutput : Text := .seq (block restoreControl) (.seq (lowText lowRegs) (block lastTwo))

def code : Text := .seq (block setup) (.seq (.whilePos 3 coordinate)
  (.seq (block startOutput) (.seq (.whilePos 4 (block nextOutput)) finishOutput)))

def digit (b : Bool) : ℕ := if b then 2 else 1

def packed : List Bool → ℕ
  | [] => 0
  | b :: bs => digit b + 4 * packed bs

theorem packed_lt (bs : List Bool) : packed bs < 4^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp only [packed,digit,List.length_cons,pow_succ,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem packed_append (bs cs : List Bool) : packed (bs++cs) = packed bs + 4^bs.length * packed cs := by
  induction bs with
  | nil => simp [packed]
  | cons b bs ih => simp only [List.cons_append,packed,ih,List.length_cons,pow_succ]; ring

/-- Extraction is defined at all addresses, including short public buffers. -/
theorem packed_digit (bs : List Bool) (i : ℕ) : (packed bs / 4^i) % 4 = (bs[i]?.map digit).getD 0 := by
  induction i generalizing bs with
  | zero => cases bs with
    | nil => simp [packed]
    | cons b bs => cases b <;> simp [packed,digit]
  | succ i ih =>
    cases bs with
    | nil => simp [packed]
    | cons b bs =>
      rw [pow_succ',← Nat.div_div_eq_div_mul]
      have tail : packed (b::bs)/4 = packed bs := by cases b <;> simp [packed,digit] <;> omega
      simpa [tail] using ih bs

/-- The two digits appended by a magnitude iteration are the continuation bit
and the low binary digit of the remaining natural. -/
theorem magnitude_pair (v : ℕ) (p : List Bool) : packed (p++[true,v.bodd]) =
    packed p + 4^p.length * (6+4*(v%2)) := by
  rw [packed_append,Nat.mod_two_of_bodd]
  cases v.bodd <;> simp [packed,digit]

/-- Return from a materialized public encoding on the packet footprint. -/
theorem published_of_cells (a : Input) (v : Vec a.n) (m : Memory)
    (capOut : (encVec v).length < cap a.n a.S) (head : m 0 = (encVec v).length)
    (cell : ∀ i (hi : i < (encVec v).length), m (1+i) = (digit (encVec v)[i] : ℕ)) :
    published a (some v) (Heap.slice (footprint (rootWindow a)) m) := by
  intro u same
  have below (i : ℕ) (h : i < cap a.n a.S) : i ∈ footprint (rootWindow a) := by
    simp [footprint,rootWindow]; omega
  have eqn i (hi : i < cap a.n a.S) := same i (m i) (by simp [Heap.slice,below i hi])
  have hd := (eqn 0 (by omega)).trans head
  have val (i : Fin (u 0).toNat) : u (1+i.val) = if (encVec v)[i.val]'(by simpa [hd] using i.isLt) then 2 else 1 := by
    rw [eqn _ (by omega),cell _ (by simpa [hd] using i.isLt)]; cases (encVec v)[i.val] <;> rfl
  have wf : WellFormedBuffer u := ⟨by rw [hd]; positivity,fun i => by rw [val i]; split <;> simp⟩
  have stream : readBits u = encVec v := by
    apply List.ext_getElem (by simp [readBits,hd])
    intro i h hi
    have h' : i < (u 0).toNat := by simpa [hd] using hi
    simp only [readBits,List.getElem_ofFn,val ⟨i,h'⟩]; cases (encVec v)[i] <;> decide
  exact ⟨wf,by simpa [hd] using capOut,by simp [decodeOutput,wf,stream,decodeVec_encVec]⟩

private structure Space (w : Window) (T : ℕ) : Prop where
  bankRoom : 257 < w.hi
  width : 2*T+520 ≤ (w.env 0).width

private theorem Space.word {w T} (s : Space w T) {n : ℕ} (h : n ≤ 4^(T+2)) :
    bits (n : ℤ) ≤ (w.env 0).width := by
  have small := Nat.size_le_size (h.trans_eq (pow_mul (2:ℕ) 2 (T+2)).symm)
  rw [Nat.size_pow] at small
  change n.size ≤ _; have := s.width; omega

private theorem Space.powWord {w T} (s : Space w T) {k : ℕ} (h : k ≤ T+2) :
    bits ((4:ℤ)^k) ≤ (w.env 0).width := by
  exact_mod_cast s.word (Nat.pow_le_pow_right (by decide : 0 < 4) h)

private theorem Space.lenWord {w T} (s : Space w T) {k : ℕ} (h : k ≤ T+2) :
    bits (k : ℤ) ≤ (w.env 0).width := (Implementation.MatrixParsing.addressBits_le_value k).trans
      (h.trans (by have := s.width; omega))

private theorem Space.small {w T} (s : Space w T) (n : ℤ) (h : bits n ≤ 520) :
    bits n ≤ (w.env 0).width := h.trans (by have := s.width; omega)

private structure Acc (m : Memory) (p : List Bool) : Prop where
  value : m 1 = packed p
  power : m 5 = (4:ℤ)^p.length
  count : m 6 = p.length

private def valueCells : Finset ℕ := {1,5,6,10,11,256}
private structure Literals (m : Memory) : Prop where
  one : m 7 = 1
  two : m 8 = 2
  four : m 9 = 4
  zero : m 13 = 0
  sixteen : m 15 = 16
  six : m 16 = 6

private theorem Literals.keep {m u} (orig : Literals m) (same : SameOutside valueCells m u) : Literals u :=
  ⟨(same 7 (by decide)).trans orig.one,(same 8 (by decide)).trans orig.two,
    (same 9 (by decide)).trans orig.four,(same 13 (by decide)).trans orig.zero,
    (same 15 (by decide)).trans orig.sixteen,(same 16 (by decide)).trans orig.six⟩

private theorem Acc.transfer {m p} (h : Acc m p) : Acc (m.update ctl 1) p := by
  obtain ⟨v,b,n⟩ := h
  constructor <;> simp [Finsupp.update_apply,show ctl = 256 from rfl,v,b,n]

set_option maxRecDepth 4096

local macro "write_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [evalBlock,safeBlock,safeOp,writesIn,
    Named.Op.lower,bank,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply, *] <;> (repeat' apply And.intro) <;> first | assumption | exact True.intro | omega | skip)

private theorem pair_step {w T} (space : Space w T) (p : List Bool) (v : ℕ) (m : Memory)
    (room : p.length+2 ≤ T) (word : bits (v : ℤ) ≤ (w.env 0).width)
    (acc : Acc m p) (lit : Literals m) (mag : m 10 = v) :
    let u := evalBlock digitPair m
    Steps w (block digitPair) m u 8 ∧ SameOutside valueCells m u ∧ Acc u (p++[true,v.bodd]) ∧ u 10 = v/2 := by
  have bankRoom := space.bankRoom
  obtain ⟨av,ap,al⟩ := acc
  obtain ⟨one,two,four,zero,sixteen,six⟩ := lit
  have bitsPower := space.powWord (show p.length ≤ T+2 by omega)
  have bitsValue := space.word ((packed_lt p).le.trans (Nat.pow_le_pow_right (by decide) (show p.length ≤ T+2 by omega)))
  have bitsLen := space.lenWord (show p.length ≤ T+2 by omega)
  have wm := Nat.mod_lt v (by decide : 0 < 2)
  have mulBound : (6+4*(v%2)) * 4^p.length ≤ 4^(T+2) := by
    calc _ ≤ 16*4^p.length := Nat.mul_le_mul_right _ (by omega)
         _ = 4^(p.length+2) := by rw [pow_add]; ring
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have mword := space.word mulBound
  have pairEq : ((v : ℤ)%2*4+6)*4^p.length = ((6+4*(v%2))*4^p.length : ℕ) := by push_cast; ring
  have sumEq : (packed p : ℤ) + ((v : ℤ)%2*4+6)*4^p.length = packed (p++[true,v.bodd]) := by
    rw [magnitude_pair]; push_cast; ring
  have small0 := space.small 0 (by decide); have small1 := space.small 1 (by decide)
  have small2 := space.small 2 (by decide); have small4 := space.small 4 (by decide)
  have small6 := space.small 6 (by decide); have small10 := space.small 10 (by decide)
  have small16 := space.small 16 (by decide)
  have safe : safeBlock w digitPair m := by
    rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with e|e <;>
      have ei : (v:ℤ)%2 = _ := congrArg (fun n : ℕ => (n:ℤ)) e <;>
      simp [e] at mword <;> unfold digitPair <;> write_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (d := valueCells) (ops := digitPair) (by simp [writesIn,valueCells,digitPair,Named.Op.lower,bank,Op.writeAddress]),?_,?_⟩
  · constructor
    · unfold digitPair; write_eval; simpa [add_comm,mul_comm] using sumEq
    · simp [digitPair,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ap,sixteen,pow_add]
    · simp [digitPair,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,al,two]
  · simp [digitPair,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,mag,two]

private abbrev pairs (v : ℕ) := v.bits.flatMap fun b => [true,b]

private theorem pairs_step (v : ℕ) (hv : 0 < v) : pairs v = [true,v.bodd] ++ pairs (v/2) := by
  unfold pairs
  rw [Preprocessing.NatEncoding.bits_cons v hv,Nat.mod_two_of_bodd]
  cases v.bodd <;> rfl

private theorem scan_pairs {w T} (space : Space w T) (v : ℕ) (p : List Bool) (m : Memory)
    (room : p.length+(pairs v).length ≤ T) (word : bits (v : ℤ) ≤ (w.env 0).width)
    (acc : Acc m p) (lit : Literals m) (mag : m 10 = v) :
    ∃ u, Steps w (.whilePos 10 (block digitPair)) m u (11*v.bits.length+3) ∧
      SameOutside valueCells m u ∧ Acc u (p++pairs v) := by
  have reg : ctl < w.hi := by have := space.bankRoom; change 256 < _; omega
  have owned : ctl ∈ valueCells := by decide
  induction v using Nat.strong_induction_on generalizing p m with
  | h v ih =>
    by_cases hv : v = 0
    · subst v
      have endRun := Steps.whileDone (r := (10 : Fin 256)) (body := block digitPair) (by change ¬0 < m 10; omega) reg (mag ▸ word)
      exact ⟨_,by simpa using endRun,(SameOutside.refl valueCells m).update owned 1,by simpa [pairs] using acc.transfer⟩
    · have pos : 0 < v := Nat.pos_of_ne_zero hv
      have ps := pairs_step v pos
      have pl := congrArg List.length ps
      simp only [List.length_append,List.length_cons,List.length_nil] at pl
      have sub := Nat.div_lt_self pos (by decide : 1 < 2)
      have bounds := pair_step space p v m (by omega) word acc lit mag
      let a := evalBlock digitPair m
      let b := a.update ctl 1
      have keep : SameOutside valueCells m b := bounds.2.1.update owned 1
      have guard : b 10 = ((v/2 : ℕ) : ℤ) := by simpa [b,show ctl = 256 from rfl,Finsupp.update_apply] using bounds.2.2.2
      obtain ⟨u,rest,kept,ret⟩ := ih (v/2) sub (p++[true,v.bodd]) b (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        ((cast_bits_le sub.le).trans word) bounds.2.2.1.transfer (lit.keep keep) guard
      have trace := Steps.whileMore (r := (10 : Fin 256)) (by change 0 < m 10; omega) reg (mag ▸ word) bounds.1 rest
      have len := congrArg List.length (Preprocessing.NatEncoding.bits_cons v pos)
      simp only [List.length_cons] at len
      refine ⟨u,?_,keep.trans kept,?_⟩
      · convert trace using 1; omega
      · simpa only [ps,List.append_assoc] using ret

private theorem append_end {w T} (space : Space w T) (p : List Bool) (m : Memory)
    (room : p.length < T) (acc : Acc m p) (lit : Literals m) :
    let u := evalBlock endNat m
    Steps w (block endNat) m u 3 ∧ SameOutside valueCells m u ∧ Acc u (p++[false]) := by
  have bankRoom := space.bankRoom
  obtain ⟨av,ap,al⟩ := acc
  obtain ⟨one,two,four,zero,sixteen,six⟩ := lit
  have pw := space.powWord (show p.length ≤ T+2 by omega)
  have lw := space.lenWord (show p.length ≤ T+2 by omega)
  have vw := space.word ((packed_lt p).le.trans (Nat.pow_le_pow_right (by decide) (show p.length ≤ T+2 by omega)))
  have w1 := space.small 1 (by decide); have w4 := space.small 4 (by decide)
  have safe : safeBlock w endNat m := by unfold endNat; write_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (d := valueCells) (ops := endNat) (by simp [writesIn,endNat,valueCells,Named.Op.lower,bank,Op.writeAddress]),?_⟩
  constructor <;> simp [endNat,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,one,four,av,ap,al,packed_append,packed,digit,pow_succ]

private theorem natural {w T} (space : Space w T) (v : ℕ) (p : List Bool) (m : Memory)
    (room : p.length+(encNat v).length ≤ T) (word : bits (v : ℤ) ≤ (w.env 0).width)
    (acc : Acc m p) (lit : Literals m) (mag : m 10 = v) :
    ∃ u, Steps w magnitude m u (11*v.bits.length+6) ∧ SameOutside valueCells m u ∧ Acc u (p++encNat v) := by
  change p.length+(pairs v++[false]).length ≤ T at room
  simp only [List.length_append,List.length_cons,List.length_nil] at room
  obtain ⟨u,trace,keep,out⟩ := scan_pairs space v p m (by omega) word acc lit mag
  obtain ⟨codeRun,finish,words⟩ := append_end space _ u (by simp only [List.length_append]; omega) out (lit.keep keep)
  exact ⟨_,trace.seq codeRun,keep.trans finish,by simpa [encNat,pairs,List.append_assoc] using words⟩

private def readCells : Finset ℕ := {10,11,12,256}
private def coordinateCells : Finset ℕ := {1,3,4,5,6,10,11,12,256}

private theorem Literals.keepCoord {m u} (lit : Literals m) (keep : SameOutside coordinateCells m u) : Literals u :=
  ⟨(keep _ (by decide)).trans lit.one,(keep _ (by decide)).trans lit.two,(keep _ (by decide)).trans lit.four,
    (keep _ (by decide)).trans lit.zero,(keep _ (by decide)).trans lit.sixteen,(keep _ (by decide)).trans lit.six⟩

private theorem Acc.keepRead {m u p} (acc : Acc m p) (keep : SameOutside readCells m u) : Acc u p :=
  ⟨(keep _ (by decide)).trans acc.value,(keep _ (by decide)).trans acc.power,(keep _ (by decide)).trans acc.count⟩

private theorem sign_input {w T} (space : Space w T) (m : Memory) (z : ℤ) (ptr : ℕ)
    (loc : m 4 = ptr) (read : m ptr = z) (fits : ptr < w.hi) (zero : m 13 = 0)
    (word : bits z ≤ (w.env 0).width) : ∃ u k, Steps w (.seq (block readNum) signedMagnitude) m u k ∧
      k ≤ 6 ∧ SameOutside readCells m u ∧ u 10 = z.natAbs ∧ u 11 = digit (decide (z < 0)) := by
  have bankRoom := space.bankRoom
  have ctr : ctl < w.hi := by change 256 < _; omega
  have pword := (cast_bits_le fits.le).trans (show addressBits w.hi ≤ (w.env 0).width by simp [Window.env]; omega)
  have nz : bits (-z) ≤ (w.env 0).width := by simpa [bits,FasterSVP.RAM.bits] using word
  have zeroW := space.small 0 (by decide); have oneW := space.small 1 (by decide); have twoW := space.small 2 (by decide)
  let a := evalBlock readNum m
  have safe : safeBlock w readNum m := by unfold readNum; write_eval
  have kept : SameOutside readCells m a := evalBlock_frame (by simp [readNum,writesIn,readCells,Named.Op.lower,bank,Op.writeAddress])
  have val : a 10 = z := by dsimp [a,readNum]; write_eval
  have neg : a 12 = -z := by dsimp [a,readNum]; write_eval
  have zero' : a 13 = 0 := (kept _ (by decide)).trans zero
  by_cases h : z < 0
  · let ops : Ops := [.add 10 12 13,.const 11 2]
    have ok : safeBlock w ops a := by dsimp [ops]; write_eval
    have eqAbs : (z.natAbs : ℤ) = -z := (Int.natCast_natAbs z).trans (abs_of_neg h)
    have run := Steps.ifTrue (r := (12 : Fin 256)) (b := block [.const 11 1])
      (by change 0 < a 12; omega) ctr (neg ▸ nz) (Steps.block _ ok)
    refine ⟨_,_,(Steps.block _ safe).seq run,by decide,kept.trans (evalBlock_frame (by simp [ops,writesIn,readCells,Named.Op.lower,bank,Op.writeAddress])),?_,?_⟩
    all_goals dsimp [ops]; simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,neg,zero',eqAbs,h,digit]
  · let ops : Ops := [.const 11 1]
    have ok : safeBlock w ops a := by dsimp [ops]; write_eval
    have eqAbs : (z.natAbs : ℤ) = z := (Int.natCast_natAbs z).trans (abs_of_nonneg (by omega))
    have run := Steps.ifFalse (r := (12 : Fin 256)) (a := block [.add 10 12 13,.const 11 2])
      (by change ¬0 < a 12; omega) ctr (neg ▸ nz) (Steps.block _ ok)
    refine ⟨_,_,(Steps.block _ safe).seq run,by decide,kept.trans ((evalBlock_frame (d := readCells)
      (by simp [ops,writesIn,readCells,Named.Op.lower,bank,Op.writeAddress])).update (by decide) 1),?_,?_⟩
    all_goals dsimp [ops]; simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,val,show ctl = 256 from rfl,eqAbs,h,digit]

private theorem append_sign {w T} (space : Space w T) (p : List Bool) (b : Bool) (m : Memory)
    (room : p.length < T) (acc : Acc m p) (lit : Literals m) (tag : m 11 = digit b) :
    let u := evalBlock signWord m
    Steps w (block signWord) m u 4 ∧ SameOutside ({1,5,6,11} : Finset ℕ) m u ∧ Acc u (p++[b]) := by
  have bankRoom := space.bankRoom
  obtain ⟨av,ap,al⟩ := acc
  obtain ⟨one,two,four,zero,sixteen,six⟩ := lit
  have pw := space.powWord (show p.length ≤ T+2 by omega)
  have vw := space.word ((packed_lt p).le.trans (Nat.pow_le_pow_right (by decide) (show p.length ≤ T+2 by omega)))
  have lw := space.lenWord (show p.length ≤ T+2 by omega)
  have w1 := space.small 1 (by decide); have w2 := space.small 2 (by decide); have w4 := space.small 4 (by decide)
  have twice : 2*4^p.length ≤ 4^(T+2) := (show 2*4^p.length ≤ 4^(p.length+1) by rw [pow_succ]; omega).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have wt : bits (2*4^p.length : ℤ) ≤ (w.env 0).width := by exact_mod_cast space.word twice
  have safe : safeBlock w signWord m := by cases b <;> simp [digit] at tag <;> unfold signWord <;> write_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (ops := signWord) (by simp [writesIn,signWord,Named.Op.lower,bank,Op.writeAddress]),?_⟩
  constructor <;> simp [signWord,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,av,ap,al,tag,one,four,packed_append,packed,pow_succ,mul_comm]

private theorem one_coordinate {w T} (space : Space w T) (q : ℚ) (p : List Bool) (m : Memory) (ptr n : ℕ)
    (room : p.length+(encRat q).length ≤ T) (capacity : ptr+2 ≤ w.hi) (ptrReg : m 4 = ptr) (count : m 3 = (n+1 : ℕ))
    (num : m ptr = q.num) (den : m (ptr+1) = q.den) (heap : 257 < ptr)
    (wNum : bits q.num ≤ (w.env 0).width) (wDen : bits (q.den : ℤ) ≤ (w.env 0).width)
    (wCnt : bits ((n+1 : ℕ) : ℤ) ≤ (w.env 0).width) (acc : Acc m p) (lit : Literals m) :
    ∃ u k, Steps w coordinate m u k ∧ k ≤ 32+11*(encRat q).length ∧ SameOutside coordinateCells m u ∧
      Acc u (p++encRat q) ∧ u 4 = (ptr+2 : ℕ) ∧ u 3 = n := by
  let b := decide (q.num < 0)
  let pn := p++[b]
  let pd := pn++encNat q.num.natAbs
  have len : p.length+1+(encNat q.num.natAbs).length+(encNat q.den).length ≤ T := by
    simpa [encRat,encInt,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using room
  have bankRoom := space.bankRoom
  obtain ⟨a,k,first,small,fa,mag,tag⟩ := sign_input space m q.num ptr ptrReg num (by omega) lit.zero wNum
  let c := evalBlock signWord a
  obtain ⟨signText,fs,wordState⟩ := append_sign space p b a (by omega) (acc.keepRead fa) (lit.keepCoord (fa.mono (by decide))) tag
  have initial : SameOutside coordinateCells m c := (fa.mono (by decide)).trans (fs.mono (by decide))
  have mag' : c 10 = q.num.natAbs := (fs _ (by decide)).trans mag
  have wn : bits (q.num.natAbs : ℤ) ≤ (w.env 0).width := wNum
  obtain ⟨d,firstNat,fd,outNum⟩ := natural space q.num.natAbs pn c
    (by dsimp [pn]; simp only [List.length_append,List.length_cons,List.length_nil]; omega) wn wordState (lit.keepCoord initial) mag'
  have preRead : SameOutside coordinateCells m d := initial.trans (fd.mono (by decide))
  have loc : d 4 = ptr := (fd 4 (by decide)).trans ((fs 4 (by decide)).trans ((fa 4 (by decide)).trans ptrReg))
  have denom : d (ptr+1) = q.den := (preRead _ (by simp [coordinateCells]; omega)).trans den
  have lo := (lit.keepCoord preRead).one
  have pw (i : ℕ) (hi : i ≤ w.hi) : bits (i : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le hi).trans (by simp [Window.env]; omega)
  have p0 := pw ptr (by omega)
  have p1 : bits ((ptr:ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast pw (ptr+1) (by omega)
  have oneW := space.small 1 (by decide)
  have noAlias : ptr ≠ 3 := by omega
  have readSafe : safeBlock w readDen d := by unfold readDen; write_eval
  let e := evalBlock readDen d
  have fe : SameOutside ({4,10} : Finset ℕ) d e := evalBlock_frame (by simp [readDen,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have preDen := preRead.trans (fe.mono (show _ ⊆ coordinateCells by decide))
  have magDen : e 10 = q.den := by dsimp [e,readDen]; write_eval
  have accDen : Acc e pd := ⟨(fe _ (by decide)).trans outNum.value,(fe _ (by decide)).trans outNum.power,(fe _ (by decide)).trans outNum.count⟩
  obtain ⟨f,denNat,ff,outDen⟩ := natural space q.den pd e
    (by dsimp [pd,pn]; simp only [List.length_append,List.length_cons,List.length_nil]; omega) wDen accDen (lit.keepCoord preDen) magDen
  have preLast := preDen.trans (ff.mono (show _ ⊆ coordinateCells by decide))
  have pointer : f 4 = (ptr+1 : ℕ) := by rw [ff 4 (by decide)]; dsimp [e,readDen]; write_eval
  have rem : f 3 = (n+1 : ℕ) := (ff _ (by decide)).trans ((fe _ (by decide)).trans
    ((fd _ (by decide)).trans ((fs _ (by decide)).trans ((fa _ (by decide)).trans count))))
  have one := (lit.keepCoord preLast).one
  have safe : safeBlock w advance f := by unfold advance; write_eval
  have done_ : SameOutside ({3,4} : Finset ℕ) f (evalBlock advance f) := evalBlock_frame (by simp [advance,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have out : Acc (evalBlock advance f) (pd++encNat q.den) := ⟨(done_ _ (by decide)).trans outDen.value,
    (done_ _ (by decide)).trans outDen.power,(done_ _ (by decide)).trans outDen.count⟩
  have regroup : pd++encNat q.den = p++encRat q := by simp [pd,pn,b,encRat,encInt,List.append_assoc]
  have whole := first.seq (signText.seq (firstNat.seq ((Steps.block _ readSafe).seq (denNat.seq (Steps.block _ safe)))))
  refine ⟨_,_,whole,?_,preLast.trans (done_.mono (by decide)),regroup ▸ out,?_,?_⟩
  · simp only [encRat,encInt,List.length_append,List.length_cons,Preprocessing.NatEncoding.encNat_length]; change k+(4+(_+(2+(_+2)))) ≤ _; omega
  all_goals unfold advance; write_eval

private abbrev rawWords (qs : List ℚ) := qs.flatMap wordsQ
private abbrev encoding (qs : List ℚ) := qs.flatMap encRat
private def Reads (m : Memory) (ptr : ℕ) (xs : List ℤ) := ∀ i (hi : i < xs.length), m (ptr+i) = xs[i]

private theorem raw_length (qs : List ℚ) : (rawWords qs).length = 2*qs.length := by
  induction qs with | nil => rfl | cons x xs ih => simp [rawWords,wordsQ] at *; omega

private theorem scan_coordinates {w T} (space : Space w T) (qs : List ℚ) (p : List Bool) (ptr : ℕ) (m : Memory)
    (room : p.length+(encoding qs).length ≤ T) (capacity : ptr+2*qs.length ≤ w.hi) (heap : 257 < ptr)
    (loc : m 4 = ptr) (count : m 3 = qs.length) (read : Reads m ptr (rawWords qs))
    (width : ∀ z ∈ rawWords qs, bits z ≤ (w.env 0).width) (cw : bits (qs.length : ℤ) ≤ (w.env 0).width)
    (acc : Acc m p) (lit : Literals m) :
    ∃ u k, Steps w (.whilePos 3 coordinate) m u k ∧ k ≤ 35*qs.length+11*(encoding qs).length+3 ∧
      SameOutside coordinateCells m u ∧ Acc u (p++encoding qs) := by
  have reg : ctl < w.hi := by have := space.bankRoom; change 256 < _; omega
  induction qs generalizing ptr m p with
  | nil =>
    have off : ¬0 < m 3 := by simpa using count.le
    exact ⟨_,_,Steps.whileDone (r := (3 : Fin 256)) off reg (count ▸ cw),by simp [encoding],
      (SameOutside.refl _ m).update (by decide) 1,by simpa using acc.transfer⟩
  | cons q qs ih =>
    change Reads m ptr (q.num :: (q.den:ℤ) :: rawWords qs) at read
    change ∀ z ∈ q.num :: (q.den:ℤ) :: rawWords qs, _ at width
    have num := read 0 (by simp); simp only [Nat.add_zero,List.getElem_cons_zero] at num
    have den := read 1 (by simp); simp only [List.getElem_cons_succ,List.getElem_cons_zero] at den
    change ptr+2*(qs.length+1) ≤ w.hi at capacity
    change m 3 = ((qs.length+1 : ℕ) : ℤ) at count
    have room' : p.length+(encRat q).length+(encoding qs).length ≤ T := by simpa only [encoding,List.flatMap_cons,List.length_append,Nat.add_assoc] using room
    obtain ⟨u,k,body,paid,keep,buffer,next,remaining⟩ := one_coordinate space q p m ptr qs.length
      (by omega) (by omega) loc count num den heap (width _ (by simp)) (width _ (by simp)) cw acc lit
    let v := u.update ctl 1
    have saved : SameOutside coordinateCells m v := keep.update (by decide) 1
    have words : Reads v (ptr+2) (rawWords qs) := by
      intro i hi
      rw [saved _ (by simp [coordinateCells]; omega)]
      have nextWord := read (i+2) (by simp only [List.length_cons]; omega)
      change m (ptr+(i+2)) = (rawWords qs)[i] at nextWord
      simpa only [Nat.add_assoc,Nat.add_comm 2 i] using nextWord
    have pointer : v 4 = (ptr+2 : ℕ) := by simpa [v,show ctl = 256 from rfl,Finsupp.update_apply] using next
    have rem : v 3 = qs.length := by simpa [v,show ctl = 256 from rfl,Finsupp.update_apply] using remaining
    obtain ⟨z,j,rest,cost,frame,out⟩ := ih (p++encRat q) (ptr+2) v (by simpa only [List.length_append] using room')
      (by omega) (by omega) pointer rem words (fun t ht => width t (by simp [ht]))
      ((cast_bits_le (Nat.le_succ _)).trans cw) buffer.transfer (lit.keepCoord saved)
    have test : 0 < m 3 := by omega
    refine ⟨z,_,Steps.whileMore (r := (3 : Fin 256)) test reg (count ▸ cw) body rest,?_,saved.trans frame,?_⟩
    · change 1+k+2+j ≤ 35*(qs.length+1)+11*(encRat q++encoding qs).length+3
      rw [List.length_append]; omega
    · simpa only [encoding,List.flatMap_cons,List.append_assoc] using out

private theorem setup_spec {w T} (space : Space w T) (m : Memory) (ptr n : ℕ) (heap : 257 < ptr) (fits : ptr+1 ≤ w.hi)
    (base : m 0 = ptr) (head : m ptr = (2*n : ℕ)) (cw : bits ((2*n : ℕ) : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock setup m
    Steps w (block setup) m u 12 ∧ SameOutside (Finset.range 257) m u ∧ Acc u [] ∧ Literals u ∧
      u 4 = (ptr+1 : ℕ) ∧ u 3 = n := by
  have bankRoom := space.bankRoom
  have pw : bits (ptr : ℤ) ≤ (w.env 0).width := (cast_bits_le (show ptr ≤ w.hi by omega)).trans (by simp [Window.env]; omega)
  have w0 := space.small 0 (by decide); have w1 := space.small 1 (by decide); have w2 := space.small 2 (by decide)
  have w4 := space.small 4 (by decide); have w6 := space.small 6 (by decide); have w16 := space.small 16 (by decide)
  have safe : safeBlock w setup m := by
    unfold setup; write_eval <;> simp (disch := omega) [ite_eq_right] <;> exact_mod_cast cw
  refine ⟨Steps.block _ safe,evalBlock_frame (by simp [setup,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_,?_,?_,?_⟩
  · constructor <;> simp [setup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,packed]
  · constructor <;> simp [setup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  · simp [setup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base]
  · simp (disch := omega) [setup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,ite_eq_right,head]

private def numberAt (bs : List Bool) (i : ℕ) := packed bs / 4^i
private def tagAt (bs : List Bool) (i : ℕ) := ((bs[i]?.map digit).getD 0 : ℕ)

private theorem tagAt_le (bs : List Bool) (i : ℕ) : tagAt bs i ≤ 2 := by
  unfold tagAt
  cases bs[i]? with | none => decide | some b => cases b <;> decide

private theorem numberAt_succ (bs : List Bool) (i : ℕ) : numberAt bs i / 4 = numberAt bs (i+1) := by
  simp [numberAt,Nat.div_div_eq_div_mul,pow_succ]

private structure OutputRegs (bs : List Bool) (i : ℕ) (m : Memory) : Prop where
  quotient : m 2 = numberAt bs i
  cursor : m 3 = (1+i : ℕ)
  remaining : m 4 = (bs.length : ℤ)-i
  four : m 5 = 4
  one : m 6 = 1

private def outputWrites (bs : List Bool) (i : ℕ) : Finset ℕ := {2,3,4,7,256} ∪ Finset.Ico (1+i) (1+bs.length)

private theorem output_start {w T} (space : Space w T) (bs : List Bool) (m : Memory) (room : bs.length ≤ T)
    (acc : Acc m bs) (lit : Literals m) : let u := evalBlock startOutput m
    Steps w (block startOutput) m u 8 ∧ SameOutside (Finset.range 257) m u ∧
      u 0 = bs.length ∧ u 1 = packed bs ∧ OutputRegs bs 8 u := by
  obtain ⟨av,ap,al⟩ := acc
  have zero := lit.zero
  have bankRoom := space.bankRoom
  have vw := space.word ((packed_lt bs).le.trans (Nat.pow_le_pow_right (by decide) (show bs.length ≤ T+2 by omega)))
  have lw := space.lenWord (show bs.length ≤ T+2 by omega)
  have w0 := space.small 0 (by decide); have w1 := space.small 1 (by decide); have w4 := space.small 4 (by decide)
  have w8 := space.small 8 (by decide); have w9 := space.small 9 (by decide); have w16 := space.small 65536 (by decide)
  have safe : safeBlock w startOutput m := by unfold startOutput; write_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (by simp [startOutput,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_,?_,?_⟩
  · unfold startOutput; write_eval
  · unfold startOutput; write_eval
  · constructor <;> simp [startOutput,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,al,av,numberAt]

private theorem high_step {w T} (space : Space w T) (bs : List Bool) (m : Memory) (i : ℕ)
    (room : bs.length ≤ T) (cap : bs.length < w.hi) (low : 8 ≤ i) (more : i < bs.length)
    (regs : OutputRegs bs i m) : let u := evalBlock nextOutput m
    Steps w (block nextOutput) m u 5 ∧ SameOutside (outputWrites bs i) m u ∧
      OutputRegs bs (i+1) u ∧ u (1+i) = tagAt bs i := by
  have bankRoom := space.bankRoom
  obtain ⟨q,c,r,four,one⟩ := regs
  have vw := space.word (((Nat.div_le_self (packed bs) (4^i)).trans (packed_lt bs).le).trans
    (Nat.pow_le_pow_right (by decide) (show bs.length ≤ T+2 by omega)))
  change bits (numberAt bs i : ℤ) ≤ _ at vw
  have tag : (numberAt bs i : ℤ)%4 = tagAt bs i := by exact_mod_cast packed_digit bs i
  have digitWidth := space.word ((tagAt_le bs i).trans (show 2 ≤ 4^(T+2) by
    exact (by decide : 2 ≤ 4^2).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have cursorW : bits ((1+i : ℕ) : ℤ) ≤ (w.env 0).width := space.lenWord (by omega)
  have remW : bits ((bs.length : ℤ)-i) ≤ (w.env 0).width := by rw [← Nat.cast_sub more.le]; apply space.lenWord; omega
  have oneW := space.small 1 (by decide); have fourW := space.small 4 (by decide)
  have castAddr : (1+(i:ℤ)).toNat = 1+i := by omega
  have addr : (m 3).toNat = 1+i := by simp [c,castAddr]
  have away (n : ℕ) (hn : n ≤ 7) : n ≠ 1+i := by omega
  have away' (n : ℕ) (hn : n ≤ 7) : 1+i ≠ n := by omega
  have safe : safeBlock w nextOutput m := by
    simp (disch := omega) [nextOutput,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      Finsupp.update_apply,memoryAddresses,operands, *]
    (repeat' apply And.intro) <;> first | assumption | omega
  have frame : writesIn (outputWrites bs i) nextOutput m := by
    simp [nextOutput,writesIn,outputWrites,Named.Op.lower,bank,Op.eval,Op.writeAddress,Finsupp.update_apply,c]; omega
  refine ⟨Steps.block _ safe,evalBlock_frame frame,?_,?_⟩
  · constructor <;> simp (disch := omega) [nextOutput,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      q,c,r,four,one,ite_eq_right,← numberAt_succ,Int.natCast_ediv] <;> omega
  · simp (disch := omega) [nextOutput,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,q,c,four,tag,ite_eq_right,castAddr]

private theorem high_loop {w T} (space : Space w T) (bs : List Bool) (room : bs.length ≤ T) (cap : bs.length < w.hi)
    (i : ℕ) (low : 8 ≤ i) (atMost : i ≤ max bs.length 8) (m : Memory) (regs : OutputRegs bs i m) :
    ∃ u, Steps w (.whilePos 4 (block nextOutput)) m u (8*(bs.length-i)+3) ∧ SameOutside (outputWrites bs i) m u ∧
      ∀ j, i ≤ j → j < bs.length → 1+j ≠ 256 → u (1+j) = tagAt bs j := by
  have reg : ctl < w.hi := by change 256 < _; have := space.bankRoom; omega
  have owned : ctl ∈ outputWrites bs i := Finset.mem_union_left _ (by decide)
  have signed : bits (m 4) ≤ (w.env 0).width := by
    rw [regs.remaining]
    rcases le_total i bs.length with hi|hi
    · rw [← Nat.cast_sub hi]; exact space.lenWord (by omega)
    · rw [← neg_sub (i : ℤ) bs.length,← Nat.cast_sub hi]
      have h : i-bs.length ≤ 8 := by omega
      simpa [bits,FasterSVP.RAM.bits] using (cast_bits_le h).trans (space.small 8 (by decide))
  by_cases more : i < bs.length
  · obtain ⟨step,kept,out,digit⟩ := high_step space bs m i room cap low more regs
    let v := (evalBlock nextOutput m).update ctl 1
    have liveRegs : OutputRegs bs (i+1) v := by
      obtain ⟨a,b,c,d,e⟩ := out
      constructor <;> simp [v,show ctl = 256 from rfl,Finsupp.update_apply,a,b,c,d,e]
    obtain ⟨u,rest,frame,past⟩ := high_loop space bs room cap (i+1) (by omega) (by omega) v liveRegs
    have sub : outputWrites bs (i+1) ⊆ outputWrites bs i := by intro j; simp [outputWrites]; omega
    have run := Steps.whileMore (r := (4 : Fin 256)) (by change 0 < m 4; have := regs.remaining; omega)
      reg signed step rest
    refine ⟨u,?_,(kept.update owned 1).trans (frame.mono sub),?_⟩
    · convert run using 1; omega
    · intro j ge lt avoid
      rcases ge.eq_or_lt with rfl|hj
      · rw [frame _ (by simp [outputWrites]; omega)]
        simpa [v,show ctl = 256 from rfl,Finsupp.update_apply,avoid] using digit
      · exact past j hj lt avoid
  · have stop := Steps.whileDone (r := (4 : Fin 256)) (body := block nextOutput)
      (by change ¬0 < m 4; have := regs.remaining; omega) reg signed
    exact ⟨_,by simpa [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt more)] using stop,
      (SameOutside.refl _ m).update owned 1,by intro j ge lt; omega⟩
termination_by bs.length-i

private theorem extraction (bs : List Bool) (i : ℕ) : ((packed bs : ℤ)/4^i)%4 = tagAt bs i := by
  exact_mod_cast packed_digit bs i

private theorem quotWidth {w T} (space : Space w T) (bs : List Bool) (room : bs.length ≤ T) (i : ℕ) :
    bits ((packed bs : ℤ)/4^i) ≤ (w.env 0).width := by
  exact_mod_cast space.word (((Nat.div_le_self (packed bs) (4^i)).trans (packed_lt bs).le).trans
    (Nat.pow_le_pow_right (by decide) (show bs.length ≤ T+2 by omega)))

private theorem packedWidth {w T} (space : Space w T) (bs : List Bool) (room : bs.length ≤ T) :
    bits (packed bs : ℤ) ≤ (w.env 0).width := by simpa using quotWidth space bs room 0

private theorem restore_control {w T} (space : Space w T) (bs : List Bool) (room : bs.length ≤ T)
    (m : Memory) (av : m 1 = packed bs) (four : m 5 = 4) : let u := evalBlock restoreControl m
    Steps w (block restoreControl) m u 6 ∧ SameOutside ({2,3,4,256} : Finset ℕ) m u ∧ u 2 = 4 ∧ u 256 = tagAt bs 255 := by
  have bankRoom := space.bankRoom
  have pw := packedWidth space bs room; have quotient := quotWidth space bs room 255
  have w4 := space.small 4 (by decide); have w256 := space.small 256 (by decide)
  have wBig := space.small ((4:ℤ)^255) (by decide)
  have digitWidth := (cast_bits_le (tagAt_le bs 255)).trans (space.small 2 (by decide))
  have tag := extraction bs 255
  have safe : safeBlock w restoreControl m := by
    unfold restoreControl; write_eval
    change bits ((packed bs : ℤ)/4^255%4) ≤ _
    rwa [tag]
  refine ⟨Steps.block _ safe,evalBlock_frame (by simp [writesIn,restoreControl,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply]),?_,?_⟩
  all_goals simp [restoreControl,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,av,four]
  exact tag

private theorem low_step {w T} (space : Space w T) (bs : List Bool) (room : bs.length ≤ T) (m : Memory)
    (r : Fin 256) (lo : 3 ≤ r.val) (hi : r.val ≤ 8) (av : m 1 = packed bs) (four : m 2 = 4) :
    let u := evalBlock (lowDigit r) m
    Steps w (block (lowDigit r)) m u 3 ∧ SameOutside {r.val} m u ∧ u r.val = tagAt bs (r.val-1) := by
  have bankRoom := space.bankRoom
  have ne1 : 1 ≠ r.val := by omega
  have ne2 : 2 ≠ r.val := by omega
  have pw := packedWidth space bs room; have quotient := quotWidth space bs room (r.val-1)
  have w4 := space.small 4 (by decide)
  have powBound : bits ((4:ℤ)^(r.val-1)) ≤ (w.env 0).width := by
    have h := Nat.size_le_size (Nat.pow_le_pow_right (by decide : 0 < 4) (show r.val-1 ≤ 8 by omega))
    exact_mod_cast (show bits (((4^(r.val-1):ℕ):ℤ)) ≤ (w.env 0).width from h.trans (space.small 65536 (by decide)))
  have safe : safeBlock w (lowDigit r) m := by unfold lowDigit; write_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (by simp [lowDigit,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
  simpa [lowDigit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ne1,ne2,av,four] using extraction bs (r.val-1)

private theorem low_loop {w T} (space : Space w T) (bs : List Bool) (room : bs.length ≤ T) (rs : List (Fin 256))
    (bounds : ∀ r ∈ rs, 3 ≤ r.val ∧ r.val ≤ 8) (m : Memory) (av : m 1 = packed bs) (four : m 2 = 4) :
    ∃ u, Steps w (lowText rs) m u (3*rs.length) ∧ SameOutside (rs.map Fin.val).toFinset m u ∧
      ∀ r ∈ rs, u r.val = tagAt bs (r.val-1) := by
  induction rs generalizing m with
  | nil => exact ⟨m,Steps.skip w m,SameOutside.refl _ m,by simp⟩
  | cons r rs ih =>
    obtain ⟨lo,hi⟩ := bounds r (by simp)
    obtain ⟨step,first,word⟩ := low_step space bs room m r lo hi av four
    have a := (first 1 (by simp; omega)).trans av
    have b := (first 2 (by simp; omega)).trans four
    obtain ⟨u,rest,tail,ret⟩ := ih (fun j hj => bounds j (by simp [hj])) _ a b
    refine ⟨u,by simpa only [lowText,List.length_cons,Nat.mul_succ,Nat.add_comm 3] using step.seq rest,
      (first.mono (by simp)).trans (tail.mono (by simp)),?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|inTail
    · by_cases hm : j ∈ rs
      · exact ret j hm
      · rw [tail _ (by simpa [Fin.val_inj] using hm)]; exact word
    · exact ret _ inTail

private theorem last_two {w T} (space : Space w T) (bs : List Bool) (room : bs.length ≤ T) (m : Memory)
    (av : m 1 = packed bs) : let u := evalBlock lastTwo m
    Steps w (block lastTwo) m u 8 ∧ SameOutside ({1,2} : Finset ℕ) m u ∧ u 1 = tagAt bs 0 ∧ u 2 = tagAt bs 1 := by
  have bankRoom := space.bankRoom
  have vw := packedWidth space bs room
  have w4 := space.small 4 (by decide); have w16 := space.small 16 (by decide)
  have small (z : ℤ) (lo : 0 ≤ z) (hi : z ≤ 16) : bits z ≤ (w.env 0).width :=
    (nonneg_bits_le (cap := 16) lo hi).trans w16
  let x := (packed bs : ℤ)%16
  let y := x / 4
  have rem : 0 ≤ x ∧ x < 16 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have bound : 0 ≤ y ∧ 4*y ≤ x := by dsimp [y]; omega
  have wx := small x (by omega) (by omega); have wy := small y (by omega) (by omega)
  have w1 := small (x-y) (by omega) (by omega); have w2 := small (x-y-y) (by omega) (by omega)
  have w3 := small (x-y-y-y) (by omega) (by omega)
  have e0 := extraction bs 0; have e1 := extraction bs 1
  simp only [pow_zero,pow_one,Int.ediv_one] at e0 e1
  have digit1 : y = tagAt bs 1 := by dsimp [y,x]; omega
  have digit0 : x-y-y-y-y = tagAt bs 0 := by dsimp [y,x]; omega
  dsimp only [y,x] at wx wy w1 w2 w3 digit0 digit1
  have safe : safeBlock w lastTwo m := by
    clear digit0 digit1 e0 e1
    unfold lastTwo; write_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (by simp [writesIn,lastTwo,Named.Op.lower,bank,Op.writeAddress]),?_,?_⟩
  all_goals
    simp only [lastTwo,evalBlock,Named.Op.lower,bank,Named.Allocation.fin_address,Op.eval,Finsupp.update_apply]
    norm_num [av]
    assumption

private theorem lowRegs_mem (r : Fin 256) : r ∈ lowRegs ↔ 3 ≤ r.val ∧ r.val ≤ 8 := by
  simp [lowRegs,Fin.ext_iff]; omega

private theorem publish {w T} (space : Space w T) (bs : List Bool) (room : bs.length ≤ T)
    (cap : bs.length < w.hi) (m : Memory) (acc : Acc m bs) (lit : Literals m) :
    ∃ u k, Steps w (.seq (block startOutput) (.seq (.whilePos 4 (block nextOutput)) finishOutput)) m u k ∧
      k ≤ 8*bs.length+43 ∧ SameOutside (Finset.range w.hi) m u ∧ u 0 = bs.length ∧
      ∀ i (hi : i < bs.length), u (1+i) = (digit bs[i] : ℕ) := by
  have bankRoom := space.bankRoom
  obtain ⟨start,fs,header,value,regs⟩ := output_start space bs m room acc lit
  obtain ⟨h,loop,fh,high⟩ := high_loop space bs room cap 8 le_rfl (le_max_right ..) _ regs
  have a0 := (fh 0 (by simp [outputWrites])).trans header
  have a1 := (fh 1 (by simp [outputWrites])).trans value
  have a5 := (fh 5 (by simp [outputWrites])).trans regs.four
  obtain ⟨control,fc,r2,at256⟩ := restore_control space bs room h a1 a5
  have c1 := (fc 1 (by decide)).trans a1
  obtain ⟨b,low,fb,hb⟩ := low_loop space bs room lowRegs (fun r => (lowRegs_mem r).mp) _ c1 r2
  obtain ⟨last,ff,at1,at2⟩ := last_two space bs room b ((fb 1 (by decide)).trans c1)
  have fs' := fs.mono (Finset.range_mono (show 257 ≤ w.hi by omega))
  have fh' := fh.mono (show outputWrites bs 8 ⊆ Finset.range w.hi by intro j; simp [outputWrites]; omega)
  have fc' := fc.mono (show _ ⊆ Finset.range w.hi by intro j; simp; omega)
  have fb' := fb.mono (show _ ⊆ Finset.range w.hi by intro j; simp [lowRegs]; omega)
  have ff' := ff.mono (show _ ⊆ Finset.range w.hi by intro j; simp; omega)
  refine ⟨_,_,start.seq (loop.seq (control.seq (low.seq last))),?_,(((fs'.trans fh').trans fc').trans fb').trans ff',
    (ff 0 (by decide)).trans ((fb 0 (by decide)).trans ((fc 0 (by decide)).trans a0)),?_⟩
  · change 8+(8*(bs.length-8)+3+(6+(3*6+8))) ≤ _; omega
  · intro i hi
    suffices htag : (evalBlock lastTwo b) (1+i) = tagAt bs i by simpa [tagAt,hi] using htag
    rcases i with _|i
    · exact at1
    rcases i with _|i
    · exact at2
    rw [ff _ (by simp; omega)]
    by_cases small : 1+(i+2) ≤ 8
    · let r : Fin 256 := ⟨1+(i+2),by omega⟩
      have cell := hb r ((lowRegs_mem r).mpr ⟨by dsimp [r]; omega,small⟩)
      simpa only [r, Nat.add_sub_cancel_left] using cell
    · rw [fb _ (by simp [lowRegs]; omega)]
      by_cases scratch : 1+(i+2) = 256
      · have sameDigit : i+2 = 255 := by omega
        simpa only [scratch,sameDigit] using at256
      · rw [fc _ (by simp; omega)]
        exact high (i+2) (by omega) hi scratch

/-- The public polynomial pays for the encoded bit loops and the fixed tail. -/
private theorem budgets (a : Input) (v : Candidate a.B) (inc : incumbent a v) :
    Space (rootWindow a) (encVec v.val).length ∧
    35*a.n+19*(encVec v.val).length+58 ≤ overhead a.n a.S := by
  let X := a.n+a.S+1
  have pos : 1 ≤ X := by dsimp [X]; omega
  have n : a.n ≤ X := by dsimp [X]; omega
  have s : a.S ≤ X := by dsimp [X]; omega
  have enc := incumbent_encoding a.B a.valid v inc
  change (encVec v.val).length ≤ a.n*(6*a.S+7) at enc
  have size : (encVec v.val).length ≤ 13*X^2 := enc.trans (by
    have h := Nat.mul_le_mul n (show 6*a.S+7 ≤ 13*X by omega)
    nlinarith [h])
  have linear : X ≤ X^2 := by nlinarith [Nat.mul_le_mul_left X pos]
  have minCost : 1000*X^2 ≤ overhead a.n a.S := by
    change 1000*X^2 ≤ 10^60*X^128
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pos (by decide))
  have unit : 1 ≤ X^2 := Nat.one_le_pow _ _ pos
  refine ⟨⟨?_,?_⟩,by omega⟩
  · change 257 < cap _ _; unfold cap; omega
  · let Y := a.n+a.S+payloadBits a+2
    have Y1 : 2 ≤ Y := by dsimp [Y]; omega
    have Y2 : X^2 ≤ Y^2 := Nat.pow_le_pow_left (by dsimp [X,Y]; omega) 2
    have Ybig : 4*Y^2 ≤ Y^6 := by
      calc 4*Y^2 ≤ Y^4*Y^2 := Nat.mul_le_mul_right _ (by nlinarith [Nat.pow_le_pow_left Y1 4])
           _ = Y^6 := (pow_add Y 4 2).symm
    have Ylarge := Nat.pow_le_pow_left Y1 6
    change 2*(encVec v.val).length+520 ≤ 100*Y^6+addressBits (max (cap a.n a.S) 0)+2
    omega

private theorem rawWords_injective : Function.Injective (fun qs : List ℚ => rawWords qs) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all [rawWords,wordsQ]
  | cons q xs ih =>
    intro ys h
    cases ys with
    | nil => simp [rawWords,wordsQ] at h
    | cons t ys =>
      change q.num :: (q.den:ℤ) :: rawWords xs = t.num :: (t.den:ℤ) :: rawWords ys at h
      simp only [List.cons.injEq,Int.natCast_inj] at h
      exact congrArg₂ List.cons (Rat.ext h.1 h.2.1) (ih h.2.2)

private theorem raw_of_vec {n} (v : Vec n) : rawWords (List.ofFn v) = wordsV v := by
  simp [rawWords,wordsV,List.flatMap_def,List.map_ofFn,Function.comp_def]

private theorem encoding_of_vec {n} (v : Vec n) : encoding (List.ofFn v) = encVec v := by
  simp [encoding,encVec,List.flatMap_def,List.map_ofFn,Function.comp_def]

private theorem vec_eq {n} {x y : Vec n} (eq : wordsV x = wordsV y) : x = y :=
  List.ofFn_injective (rawWords_injective ((raw_of_vec x).trans (eq.trans (raw_of_vec y).symm)))

private def writePort (a : Input) (w : Window) : Protocol :=
  ⟨Candidate a.B,Option (Vec a.n),writable w a,published a,decodeOutput a.n,
    fun v => costed (overhead a.n a.S+(encVec v.val).length) (some v.val)⟩

private def realization (a : Input) : Realization code (writePort a (rootWindow a)) (rootWindow a)
    (fun v => some v.val) (fun v => overhead a.n a.S+(encVec v.val).length) where
  ceiling := overhead a.n a.S
  paths m entry := by
    let w := rootWindow a
    obtain ⟨v,d,inc,packetIn⟩ := entry
    let qs := List.ofFn v.val
    let bs := encVec v.val
    have raw : rawWords qs = wordsV v.val := raw_of_vec _
    have enc : encoding qs = bs := encoding_of_vec _
    have dim : qs.length = a.n := List.length_ofFn
    have physical : holds (packet w (wordsV v.val)) m := ⟨d,packetIn⟩
    have data := packetData physical
    have size : (wordsV v.val).length = 2*a.n := by rw [← raw,raw_length,dim]
    have endPtr : w.ptr+2*a.n+1 ≤ w.hi := size ▸ data.room
    have width (x : ℕ) (h : x ≤ w.hi) : bits (x : ℤ) ≤ (w.env 0).width :=
      (cast_bits_le h).trans (by simp [Window.env]; omega)
    obtain ⟨space,paid⟩ := budgets a v inc
    have capOut := incumbent_capacity a v inc
    have packetSize : m w.ptr = (2*a.n : ℕ) := size ▸ data.head
    obtain ⟨setupRun,fs,zero,lit,cursor,count⟩ := setup_spec (w := w) space m w.ptr a.n w.above (by omega)
      data.base packetSize (width _ (by omega))
    let s := evalBlock setup m
    have read : Reads s (w.ptr+1) (rawWords qs) := by
      rw [raw]; intro i hi
      rw [fs _ (by have := w.above; simp; omega)]
      exact data.word i hi
    have widths (z : ℤ) (hz : z ∈ rawWords qs) : bits z ≤ (w.env 0).width :=
      ((incumbent_bits a v inc z (raw ▸ hz)).trans (payload_fits_word a)).trans (by
        change stdWidth a ≤ stdWidth a + addressBits (max _ 0) + 2; omega)
    obtain ⟨u,k,scan,trips,fu,acc⟩ := scan_coordinates (w := w) (T := bs.length) space qs [] (w.ptr+1) s
      (by simpa only [List.length_nil,Nat.zero_add,enc] using (le_refl bs.length))
      (by rw [dim]; omega) (by have := w.above; omega) cursor (by simpa only [dim] using count) read widths
      (width _ (by rw [dim]; omega)) zero lit
    obtain ⟨z,j,publication,charge,fz,head,bytes⟩ := publish space bs le_rfl capOut u
      (by simpa only [List.nil_append,enc] using acc) (lit.keepCoord fu)
    have total : 12+(k+j) ≤ overhead a.n a.S := by rw [dim,enc] at trips; dsimp only [bs] at trips charge; omega
    have pool : Finset.range w.hi ⊆ footprint w := by intro i hi; simp only [Finset.mem_range] at hi; change i ∈ Finset.range 258 ∪ Finset.Ico 258 w.hi; simp; omega
    have small : Finset.range 257 ⊆ footprint w := by intro i hi; exact Finset.mem_union_left _ (Finset.range_mono (by decide : 257 ≤ 258) hi)
    have fc : coordinateCells ⊆ Finset.range 257 := by decide
    have frame := ((fs.mono small).trans (fu.mono (fc.trans small))).trans (fz.mono pool)
    refine ⟨z,_,setupRun.seq (scan.seq publication),total,?_⟩
    intro x F hs
    have hx : holds (packet w (wordsV x.val)) m := holds_mono (fun _ hh => hh.2) (holds_left hs)
    have eqv : x.val = v.val := vec_eq ((packet_unique _ _ _ hx).symm.trans (packet_unique _ _ _ physical))
    have out := published_of_cells a v.val z capOut head bytes
    refine ⟨replaceSlice hs (fun _ h => packet_domain h.2) frame ?_,total.trans (Nat.le_add_right ..)⟩
    change published a (some x.val) _
    rw [eqv]; exact out

private def certified (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input) (w : Window)
    (q : Request a .write) (hc : s.available r q w) :
    {c : Certificate code (protocol r sm a w q) // ∀ L, Contract c w L} := by
  cases q
  have root : w = rootWindow a := hc.1.1
  subst w
  exact ⟨(realization a).certificate,fun L => (realization a).contract L (fun _ => rfl) (fun o m => published_unique a m o)⟩

def localCertificate (s : Image) : CodeCert s .write code :=
  fun r sm a w q hc => (certified s r sm a w q hc).1

def certificate (s : Image) (part : s.part .write = code) : SlotCert s .write := install part (localCertificate s)

end LinftySVP.Layered.Main.Impl.Write
