import LinftySVP.Layered.Impl.Kit

/-! Caller-owned marshalling at the leaf list-cap check. The original parent
packet stays in place. The spill starts with the child pointer, remaining
proposals and the current list length, so the return uses no scratch register
left by the guard. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf

open Algorithm Structured Model Kit

theorem address_word {w : Window} {addr : ℕ} (h : addr ≤ w.hi) :
    bits (addr : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le h).trans (by simp [Window.env]; omega)

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

private def prepareAddresses : Ops :=
  [.const 8 0, .const 13 1, .const 14 3,
   .add 12 7 13, .add 15 12 13, .add 16 15 13, .add 17 16 13, .sub 18 7 13]

private def prepareStores : Ops :=
  [.store 7 14, .store 12 13, .store 15 9, .store 16 10, .store 1 17, .store 18 0]

private def receiveHead : Ops :=
  [.const 13 1, .load 12 0, .add 12 12 13, .add 12 0 12, .load 7 12]

private def receiveCounters : Ops := [.add 12 12 13, .load 4 12, .add 12 12 13, .load 9 12]

private def receiveTag : Ops := [.add 12 7 13, .load 5 12]

def leafLimitPrepare : Text := .seq (block prepareAddresses) (block prepareStores)

def leafLimitReceive : Text := .seq (block receiveHead) (.seq (block receiveCounters) (block receiveTag))

def prepareCost : ℕ := prepareAddresses.length + prepareStores.length
def receiveCost : ℕ := receiveHead.length + (receiveCounters.length + receiveTag.length)

private def prepareRegisters : Finset ℕ := {8,12,13,14,15,16,17,18}
private def prepareCells (c : Window) : Finset ℕ := {257} ∪ Finset.Ico (c.ptr-1) (c.ptr+4)
def prepareWrites (c : Window) : Finset ℕ := prepareRegisters ∪ prepareCells c
def receiveWrites : Finset ℕ := {4,5,7,9,12,13}

structure Prepared (w c : Window) (len limit : ℕ) (m : Memory) : Prop where
  parent : m 0 = w.ptr
  child : m 7 = c.ptr
  zero : m 8 = 0
  backlink : m (c.ptr-1) = w.ptr
  data : PacketData c [1, len, limit] (m.update 0 c.ptr)

private structure GuardAddresses (c : Window) (m : Memory) : Prop where
  child : m 7 = c.ptr
  zero : m 8 = 0
  one : m 13 = 1
  three : m 14 = 3
  first : m 12 = (c.ptr+1 : ℕ)
  second : m 15 = (c.ptr+2 : ℕ)
  third : m 16 = (c.ptr+3 : ℕ)
  brk : m 17 = (c.ptr+4 : ℕ)
  link : m 18 = (c.ptr-1 : ℕ)

local macro "leaf_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    evalBlock, safeBlock, safeOp, writesIn, Named.Op.lower, bankAddr, Op.instruction,
    Op.eval, Op.writeAddress, operands, memoryAddresses, Finsupp.update_apply,
    List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    Int.toNat_natCast, Int.reduceToNat, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem addresses_path {w c : Window} {m : Memory} (high : c.ptr+4 ≤ w.hi)
    (child : m 7 = c.ptr) :
    let u := evalBlock prepareAddresses m
    Steps w (block prepareAddresses) m u prepareAddresses.length ∧
      SameOutside prepareRegisters m u ∧ GuardAddresses c u := by
  have above := c.above
  have p0 := address_word (w := w) (show c.ptr ≤ w.hi by omega)
  have p1 := address_word (w := w) (show c.ptr+1 ≤ w.hi by omega)
  have p2 := address_word (w := w) (show c.ptr+2 ≤ w.hi by omega)
  have p3 := address_word (w := w) (show c.ptr+3 ≤ w.hi by omega)
  have one : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have three : bits 3 ≤ (w.env 0).width := address_word (w := w) (show 3 ≤ w.hi by omega)
  have z : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have inc (i : ℕ) : (i : ℤ)+1 = ((i+1 : ℕ) : ℤ) := by omega
  have safe : safeBlock w prepareAddresses m := by
    unfold prepareAddresses
    leaf_eval
  have writes : writesIn prepareRegisters prepareAddresses m := by
    unfold prepareAddresses prepareRegisters
    leaf_eval
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_⟩
  constructor <;> unfold prepareAddresses <;> leaf_eval

private theorem stores_path {w c : Window} {m : Memory} {len limit : ℕ}
    (top : c.hi = w.hi) (parentRoom : w.ptr ≤ w.hi) (childLow : 258 < c.ptr) (room : c.ptr+4 ≤ c.hi)
    (base : m 0 = w.ptr) (brkReg : m 1 = 257) (high : m 2 = w.hi)
    (addr : GuardAddresses c m) (length : m 9 = (len : ℤ)) (cap : m 10 = (limit : ℤ))
    (lengthWord : bits (len : ℤ) ≤ (w.env 0).width)
    (limitWord : bits (limit : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock prepareStores m
    Steps w (block prepareStores) m u prepareStores.length ∧
      SameOutside (prepareCells c) m u ∧ Prepared w c len limit u := by
  have above := c.above
  have room' : c.ptr+4 ≤ w.hi := room.trans top.le
  obtain ⟨c0,z,one,three,c1,c2,c3,c4,link⟩ := addr
  have words (i : ℕ) (h : i ≤ 4) : bits ((c.ptr+i : ℕ) : ℤ) ≤ (w.env 0).width :=
    address_word (by omega)
  have w0 : bits (c.ptr : ℤ) ≤ (w.env 0).width := by simpa using words 0 (by decide)
  have w1 := words 1 (by decide)
  have w2 := words 2 (by decide)
  have w3 := words 3 (by decide)
  have w4 := words 4 (by decide)
  have prev := address_word (w := w) (show c.ptr-1 ≤ w.hi by omega)
  have parentWidth := address_word (w := w) parentRoom
  have bW : bits 257 ≤ (w.env 0).width := address_word (w := w) (show 257 ≤ w.hi by omega)
  have oneW : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have threeW : bits 3 ≤ (w.env 0).width := address_word (w := w) (show 3 ≤ w.hi by omega)
  have aboveBank (i : ℕ) (hi : i < 257) (j : ℕ) : i ≠ c.ptr+j := by omega
  have belowBank (i : ℕ) (hi : i < 257) : i ≠ c.ptr-1 := by omega
  have notBreak (i : ℕ) : c.ptr+i ≠ 257 := by omega
  have notZero (i : ℕ) : c.ptr+i ≠ 0 := by omega
  have noPrev (p : ℕ) : c.ptr+p ≠ c.ptr-1 := by omega
  have firstBelow : ∀ i, i < 257 → i ≠ c.ptr := by omega
  have safe : safeBlock w prepareStores m := by
    unfold prepareStores
    simp (config := {failIfUnchanged := false}) (disch := decide) only [
      safeBlock, safeOp, Named.Op.lower, bankAddr, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, Int.toNat_natCast, Int.reduceToNat, Nat.reduceEqDiff,
      ite_false, *]
    all_goals
      (repeat' apply And.intro) <;> first | trivial | (intro d h; cases h) | omega
  have frame : writesIn (prepareCells c) prepareStores m := by
    unfold prepareCells prepareStores
    simp (config := {failIfUnchanged := false}) (disch := decide) only [
      writesIn, Named.Op.lower, bankAddr, Op.eval, Op.writeAddress,
      Finsupp.update_apply, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Int.toNat_natCast, Int.reduceToNat, Nat.reduceEqDiff,
      Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, eq_self, true_or, or_true,
      true_and, ite_false, *]
    all_goals
      (repeat' apply And.intro) <;> first | trivial | (intro d h; cases h) | omega
  let u := evalBlock prepareStores m
  have same : SameOutside (prepareCells c) m u := evalBlock_frame frame
  have reg (i : ℕ) (hi : i < 257) (hprev : i < c.ptr-1) : u i = m i :=
    same i (by simp [prepareCells]; omega)
  have prevRoom : 18 < c.ptr-1 := by omega
  let written : Memory := m.update c.ptr 3 |>.update (c.ptr+1) 1 |>.update (c.ptr+2) len
    |>.update (c.ptr+3) limit |>.update 257 (c.ptr+4 : ℕ) |>.update (c.ptr-1) w.ptr
  have last : u = written := by
    simp (disch := decide) only [u, written, prepareStores, evalBlock, Named.Op.lower, bankAddr,
      Op.eval, Finsupp.update_apply, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Int.toNat_natCast,
      Int.reduceToNat, Nat.reduceEqDiff, ite_false, *]
  change Steps w (block prepareStores) m u _ ∧ SameOutside _ m u ∧ Prepared w c len limit u
  refine ⟨Steps.block _ safe,same,⟨(reg _ (by decide) (by omega)).trans base,
    (reg _ (by decide) (by omega)).trans c0,(reg _ (by decide) (by omega)).trans z,?_,?_⟩⟩
  · rw [last]
    simp [written]
  · refine ⟨by simp,?_,?_,?_,by simp; omega,?_,?_⟩
    · have q := (reg 1 (by decide) (by omega)).trans brkReg
      simpa [Finsupp.update_apply] using q
    · have q := ((reg 2 (by decide) (by omega)).trans high).trans (congrArg Nat.cast top.symm)
      simpa [Finsupp.update_apply] using q
    · have h1 : 257 ≠ c.ptr-1 := by omega
      change (u.update 0 c.ptr) 257 = (c.ptr+4 : ℕ)
      rw [last]
      simp [written, Finsupp.update_apply, h1]
    · change (u.update 0 c.ptr) c.ptr = 3
      rw [last]
      have n0 : c.ptr ≠ 0 := by omega
      have n1 : c.ptr ≠ c.ptr-1 := by omega
      have n2 : c.ptr ≠ 257 := by omega
      simp (disch := omega) [written, Finsupp.update_apply, n0, n1, n2]
    · intro i hi
      have index : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rw [last]
      rcases index with rfl | rfl | rfl <;>
        simp (disch := omega) [written, Finsupp.update_apply, Nat.add_assoc, notBreak, notZero, noPrev]

/-- Publish the actual guard packet, backlink and break using registers 7,
9 and 10. This leaves the parent packet and the parked words available. -/
theorem prepare_path {w c : Window} {len limit : ℕ} {m : Memory}
    (top : c.hi = w.hi) (parentRoom : w.ptr ≤ w.hi) (childLow : 258 < c.ptr) (room : c.ptr+4 ≤ c.hi)
    (base : m 0 = w.ptr) (brkReg : m 1 = 257) (high : m 2 = w.hi)
    (child : m 7 = c.ptr) (length : m 9 = (len : ℤ)) (cap : m 10 = (limit : ℤ))
    (lengthWord : bits (len : ℤ) ≤ (w.env 0).width)
    (limitWord : bits (limit : ℤ) ≤ (w.env 0).width) :
    ∃ u, Steps w leafLimitPrepare m u prepareCost ∧
      SameOutside (prepareWrites c) m u ∧ Prepared w c len limit u := by
  obtain ⟨run1,keep1,a⟩ := addresses_path (room.trans top.le) child
  have h (i : ℕ) (hi : i ∉ prepareRegisters) := keep1 i hi
  obtain ⟨run2,keep2,packed⟩ := stores_path top parentRoom childLow room
    ((h 0 (by decide)).trans base) ((h 1 (by decide)).trans brkReg)
    ((h 2 (by decide)).trans high) a ((h 9 (by decide)).trans length)
    ((h 10 (by decide)).trans cap) lengthWord limitWord
  exact ⟨_,run1.seq run2,(keep1.mono Finset.subset_union_left).trans
    (keep2.mono Finset.subset_union_right),packed⟩

structure Resumed (c : Window) (left len : ℕ) (tag : ℤ) (m : Memory) : Prop where
  child : m 7 = c.ptr
  remaining : m 4 = left
  length : m 9 = len
  result : m 5 = tag

private def receiveHeadWrites : Finset ℕ := {7,12,13}
private def receiveCounterWrites : Finset ℕ := {4,9,12}
private def receiveTagWrites : Finset ℕ := {5,12}

private theorem receive_head {w c : Window} {m : Memory} {p : ℕ}
    (lo : 257 < w.ptr) (room : w.ptr+p+1 < w.hi)
    (base : m 0 = w.ptr) (header : m w.ptr = (p : ℤ))
    (child : m (w.ptr+p+1) = c.ptr) (cHi : c.ptr ≤ w.hi) :
    let u := evalBlock receiveHead m
    Steps w (block receiveHead) m u receiveHead.length ∧ SameOutside receiveHeadWrites m u ∧
      u 7 = c.ptr ∧ u 12 = (w.ptr+p+1 : ℕ) ∧ u 13 = 1 := by
  have a := address_word (w := w) (show w.ptr ≤ w.hi by omega)
  have b := address_word (w := w) (show p ≤ w.hi by omega)
  have d := address_word (w := w) (show p+1 ≤ w.hi by omega)
  have e := address_word (w := w) room.le
  have f := address_word (w := w) cHi
  have o : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have add : (p : ℤ)+1 = (p+1 : ℕ) := by omega
  have addr : (w.ptr : ℤ)+(p+1 : ℕ) = ((w.ptr+p+1 : ℕ) : ℤ) := by omega
  have np : w.ptr ≠ 13 := by omega
  have h12 : w.ptr+p+1 ≠ 12 := by omega
  have h13 : w.ptr+p+1 ≠ 13 := by omega
  have hs : safeBlock w receiveHead m := by unfold receiveHead; leaf_eval
  have ht : writesIn receiveHeadWrites receiveHead m := by unfold receiveHead receiveHeadWrites; leaf_eval
  refine ⟨Steps.block _ hs,evalBlock_frame ht,?_,?_,?_⟩ <;> unfold receiveHead <;> leaf_eval

private theorem receive_counters {w : Window} {m : Memory} {p left len : ℕ}
    (lo : 257 < p) (room : p+2 < w.hi)
    (base : m 12 = p) (one : m 13 = 1)
    (remaining : m (p+1) = left) (length : m (p+2) = len)
    (leftWord : bits (left : ℤ) ≤ (w.env 0).width)
    (lengthWord : bits (len : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock receiveCounters m
    Steps w (block receiveCounters) m u receiveCounters.length ∧
      SameOutside receiveCounterWrites m u ∧ u 4 = left ∧ u 9 = len := by
  have inc (i : ℕ) : (i : ℤ)+1 = (i+1 : ℕ) := by omega
  have p0 := address_word (w := w) (show p ≤ w.hi by omega)
  have p1 := address_word (w := w) (show p+1 ≤ w.hi by omega)
  have p2 := address_word (w := w) room.le
  have w1 : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have h12 : p+2 ≠ 12 := by omega
  have h4 : p+2 ≠ 4 := by omega
  have h1 : p+1 ≠ 12 := by omega
  have hs : safeBlock w receiveCounters m := by unfold receiveCounters; leaf_eval
  have ht : writesIn receiveCounterWrites receiveCounters m := by unfold receiveCounters receiveCounterWrites; leaf_eval
  refine ⟨Steps.block _ hs,evalBlock_frame ht,?_,?_⟩ <;> unfold receiveCounters <;> leaf_eval

private theorem receive_tag {w c : Window} {m : Memory} {tag : ℤ} (room : c.ptr+1 < w.hi)
    (child : m 7 = c.ptr) (one : m 13 = 1) (read : m (c.ptr+1) = tag)
    (tagWord : bits tag ≤ (w.env 0).width) :
    let u := evalBlock receiveTag m
    Steps w (block receiveTag) m u receiveTag.length ∧ SameOutside receiveTagWrites m u ∧ u 5 = tag := by
  have lo := c.above
  have inc : (c.ptr : ℤ)+1 = (c.ptr+1 : ℕ) := by omega
  have p0 := address_word (w := w) (show c.ptr ≤ w.hi by omega)
  have p1 := address_word (w := w) room.le
  have w1 : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have h12 : c.ptr+1 ≠ 12 := by omega
  have frame : writesIn receiveTagWrites receiveTag m := by unfold receiveTag receiveTagWrites; leaf_eval
  refine ⟨Steps.block _ (by (unfold receiveTag; leaf_eval)),evalBlock_frame frame,?_⟩
  unfold receiveTag
  leaf_eval

/-- Reload the parent counters from the parked prefix and read back the
physical child result at offset one. -/
theorem receive_path {w c : Window} {p left len : ℕ} {tag : ℤ} {m : Memory}
    (room : w.ptr+p+3 < c.ptr) (childRoom : c.ptr+1 < w.hi)
    (base : m 0 = w.ptr) (header : m w.ptr = (p : ℤ))
    (child : m (w.ptr+p+1) = c.ptr)
    (remaining : m (w.ptr+p+2) = left)
    (length : m (w.ptr+p+3) = len)
    (answer : m (c.ptr+1) = tag)
    (leftWord : bits (left : ℤ) ≤ (w.env 0).width)
    (lengthWord : bits (len : ℤ) ≤ (w.env 0).width)
    (tagWord : bits tag ≤ (w.env 0).width) :
    ∃ u, Steps w leafLimitReceive m u receiveCost ∧
      SameOutside receiveWrites m u ∧ Resumed c left len tag u := by
  have lo := w.above
  obtain ⟨hd,k1,cReg,spill,one⟩ := receive_head lo (by omega) base header child (by omega)
  have rd1 : evalBlock receiveHead m (w.ptr+p+2) = left :=
    (k1 _ (by simp [receiveHeadWrites]; omega)).trans remaining
  have rd2 : evalBlock receiveHead m (w.ptr+p+3) = len :=
    (k1 _ (by simp [receiveHeadWrites]; omega)).trans length
  obtain ⟨read,k2,leftReg,lenReg⟩ := receive_counters (p := w.ptr+p+1)
    (by omega) (by omega) spill one
    (by simpa only [Nat.add_assoc] using rd1) (by simpa only [Nat.add_assoc] using rd2)
    leftWord lengthWord
  have cr := (k2 7 (by decide)).trans cReg
  have or := (k2 13 (by decide)).trans one
  -- The frame sets differ, so the tag is transported across each set separately.
  have savedTag := (k2 _ (by have := c.above; simp [receiveCounterWrites]; omega)).trans
    ((k1 _ (by have := c.above; simp [receiveHeadWrites]; omega)).trans answer)
  obtain ⟨tagRead,k3,tr⟩ := receive_tag childRoom cr or savedTag tagWord
  have same : SameOutside receiveWrites m (evalBlock receiveTag _) :=
    ((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))
  exact ⟨_,hd.seq (read.seq tagRead),same,
    ⟨(k3 7 (by decide)).trans cr,(k3 4 (by decide)).trans leftReg,
     (k3 9 (by decide)).trans lenReg,tr⟩⟩

end LinftySVP.Layered.Main.Impl.Leaf
