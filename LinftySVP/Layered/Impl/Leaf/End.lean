import LinftySVP.Layered.Impl.Leaf.Copy

/-! A leaf return copies the retained coordinate words down to the parent
packet and publishes its tag, length and break. An interruption publishes
a one-word payload, with a zero-length copy. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf

open Algorithm Structured Model Kit

private def endSetup : Ops := [.const 13 3, .add 17 0 13]

private def endAddresses : Ops :=
  [.const 13 1, .add 14 0 13, .add 15 14 13, .add 22 14 21]

private def endStores : Ops := [.store 14 5, .store 15 9, .store 0 21, .store 1 22]

def leafEnd : Text :=
  .seq (block endSetup) (.seq Copy.code (.seq (block endAddresses) (block endStores)))

def retainedWords {n : ℕ} : Answer (List (Vec n)) → List ℤ
  | .ok xs => xs.flatMap wordsV
  | .error _ => []

def retainedLength {n : ℕ} : Answer (List (Vec n)) → ℕ
  | .ok xs => xs.length
  | .error _ => 0

def leafTag {n : ℕ} : Answer (List (Vec n)) → ℤ
  | .ok _ => 0
  | .error e => -((e.ctorIdx+1 : ℕ) : ℤ)

def endCost (words : ℕ) : ℕ := 8*words+14

structure EndInput (w : Window) (source : ℕ) {n : ℕ}
    (out : Answer (List (Vec n))) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brkReg : m 1 = 257
  top : m 2 = w.hi
  tag : m 5 = leafTag out
  count : m 9 = retainedLength out
  src : m 16 = source
  words : m 18 = (retainedWords out).length
  payloadSize : m 21 = (answerWords listWords out).length
  buffer : Copy.Stored m source (retainedWords out)

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "end_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    evalBlock, safeBlock, safeOp, writesIn, Named.Op.lower, bankAddr, Op.instruction,
    Op.eval, Op.writeAddress, operands, memoryAddresses, Finsupp.update_apply,
    List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, Int.toNat_natCast, Int.reduceToNat,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
    Finset.mem_range, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem setup_path {w : Window} {m : Memory} (base : m 0 = w.ptr) (room : w.ptr+3 ≤ w.hi) :
    let u := evalBlock endSetup m
    Steps w (block endSetup) m u endSetup.length ∧
      SameOutside {13,17} m u ∧ u 17 = (w.ptr+3 : ℕ) := by
  have lo := w.above
  have p := address_word (w := w) (show w.ptr ≤ w.hi by omega)
  have c : bits 3 ≤ (w.env 0).width := address_word (w := w) (show 3 ≤ w.hi by omega)
  have frame : writesIn {13,17} endSetup m := by unfold endSetup; end_eval
  refine ⟨Steps.block _ (by (unfold endSetup; end_eval)),evalBlock_frame frame,?_⟩
  unfold endSetup
  end_eval

private structure EndAddresses (w : Window) (size : ℕ) (m : Memory) : Prop where
  first : m 14 = (w.ptr+1 : ℕ)
  second : m 15 = (w.ptr+2 : ℕ)
  finish : m 22 = (w.ptr+size+1 : ℕ)

private theorem end_address_path {w : Window} {m : Memory} {size : ℕ}
    (base : m 0 = w.ptr) (sizeReg : m 21 = size) (room : w.ptr+size+1 ≤ w.hi)
    (room3 : w.ptr+3 ≤ w.hi) :
    let u := evalBlock endAddresses m
    Steps w (block endAddresses) m u endAddresses.length ∧
      SameOutside {13,14,15,22} m u ∧ EndAddresses w size u := by
  have lo := w.above
  have w0 := address_word (w := w) (show w.ptr ≤ w.hi by omega)
  have w1 := address_word (w := w) (show w.ptr+1 ≤ w.hi by omega)
  have wSize := address_word (w := w) (show size ≤ w.hi by omega)
  have one : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have frame : writesIn {13,14,15,22} endAddresses m := by unfold endAddresses; end_eval
  refine ⟨Steps.block _ (by (unfold endAddresses; end_eval)),evalBlock_frame frame,?_⟩
  constructor <;> unfold endAddresses <;> end_eval

private def endWrites (w : Window) : Finset ℕ := {257,w.ptr,w.ptr+1,w.ptr+2}

private theorem write_header {w : Window} {m : Memory} {size count : ℕ} {tag : ℤ}
    (base : m 0 = w.ptr) (brkReg : m 1 = 257) (sizeReg : m 21 = size)
    (tagReg : m 5 = tag) (countReg : m 9 = count)
    (room : w.ptr+size+1 ≤ w.hi) (room3 : w.ptr+3 ≤ w.hi)
    (tw : bits tag ≤ (w.env 0).width) (cw : bits (count : ℤ) ≤ (w.env 0).width)
    (addr : EndAddresses w size m) :
    let u := evalBlock endStores m
    Steps w (block endStores) m u endStores.length ∧
      SameOutside (endWrites w) m u ∧ u 257 = (w.ptr+size+1 : ℕ) ∧
      u w.ptr = size ∧ u (w.ptr+1) = tag ∧ u (w.ptr+2) = count := by
  have above := w.above
  obtain ⟨a1,a2,last⟩ := addr
  have w0 := address_word (w := w) (show w.ptr ≤ w.hi by omega)
  have w1 := address_word (w := w) (show w.ptr+1 ≤ w.hi by omega)
  have w2 := address_word (w := w) (show w.ptr+2 ≤ w.hi by omega)
  have w3 := address_word (w := w) room
  have sz := address_word (w := w) (show size ≤ w.hi by omega)
  have bW : bits 257 ≤ (w.env 0).width := address_word (w := w) (show 257 ≤ w.hi by omega)
  have before (i : ℕ) (hi : i ≤ 22) : i ≠ w.ptr := by omega
  have aboveReg (i : ℕ) (hi : i ≤ 22) : w.ptr ≠ i := by omega
  have low1 (i : ℕ) (hi : i ≤ 22) : i ≠ w.ptr+1 := by omega
  have low2 (i : ℕ) (hi : i ≤ 22) : i ≠ w.ptr+2 := by omega
  have safe : safeBlock w endStores m := by
    unfold endStores
    end_eval
    all_goals
      simp (config := {failIfUnchanged := false}) (disch := omega) only [Int.toNat_natCast, Int.reduceToNat, before, low1, low2, aboveReg, ite_false]
      first | assumption | rfl | omega
  have frame : writesIn (endWrites w) endStores m := by
    unfold endStores endWrites
    end_eval
    all_goals simp (disch := omega) only [eq_self, true_or, or_true]
  let u := evalBlock endStores m
  let updated : Memory := m.update (w.ptr+1) tag |>.update (w.ptr+2) count
    |>.update w.ptr size |>.update 257 (w.ptr+size+1 : ℕ)
  have eqn : u = updated := by
    unfold u updated endStores
    end_eval
    all_goals simp (config := {failIfUnchanged := false}) (disch := omega) only [Int.toNat_natCast, Int.reduceToNat, before, low1, low2, aboveReg, ite_false]
  change Steps w (block endStores) m u _ ∧ SameOutside _ m u ∧
    u 257 = _ ∧ u w.ptr = _ ∧ u (w.ptr+1) = _ ∧ u (w.ptr+2) = _
  have h (j : ℕ) : w.ptr+j ≠ 257 := by omega
  have nz : w.ptr ≠ 257 := by omega
  refine ⟨Steps.block _ safe,evalBlock_frame frame,?_,?_,?_,?_⟩ <;>
    rw [eqn] <;> simp [updated, Finsupp.update_apply, nz, h]

private theorem end_in_bank {w : Window} {d : Finset ℕ} (inside : ∀ i ∈ d, i < 258) :
    d ⊆ footprint w := fun i hi => Finset.mem_union_left _ (Finset.mem_range.mpr (inside i hi))

private theorem end_packet {w : Window} {n : ℕ} {a : Answer (List (Vec n))} {m : Memory}
    (base : m 0 = w.ptr) (bReg : m 1 = 257) (high : m 2 = w.hi)
    (room : w.ptr+(answerWords listWords a).length+1 ≤ w.hi)
    (brk : m 257 = (w.ptr+(answerWords listWords a).length+1 : ℕ))
    (size : m w.ptr = (answerWords listWords a).length)
    (tag : m (w.ptr+1) = leafTag a) (len : m (w.ptr+2) = retainedLength a)
    (data : Copy.Stored m (w.ptr+3) (retainedWords a)) :
    PacketData w (answerWords listWords a) m := by
  refine ⟨base,bReg,high,brk,room,size,?_⟩
  intro i hi
  cases a with
  | error why =>
    have e : i = 0 := by simp [answerWords] at hi; omega
    subst i
    simpa [answerWords,leafTag] using tag
  | ok xs =>
    cases i with
    | zero => simpa [answerWords,leafTag] using tag
    | succ i =>
      cases i with
      | zero => simpa [answerWords,listWords,retainedLength] using len
      | succ i =>
        have hi' : i < (xs.flatMap wordsV).length := by simpa [answerWords,listWords] using hi
        have stored : Copy.Stored m (w.ptr+3) (xs.flatMap wordsV) := data
        change m (w.ptr+1+(i+1+1)) = (xs.flatMap wordsV)[i]'hi'
        rw [show w.ptr+1+(i+1+1) = w.ptr+3+i by omega]
        exact stored i hi'

private theorem tag_width {w : Window} {n : ℕ} (out : Answer (List (Vec n))) (room : 4 ≤ w.hi) :
    bits (leafTag out) ≤ (w.env 0).width := by
  apply le_trans _ (address_word (w := w) (show 4 ≤ w.hi from room))
  cases out with
  | ok xs => change bits 0 ≤ 3; decide
  | error why => cases why <;> first
    | exact (by decide : bits (-1) ≤ 3)
    | exact (by decide : bits (-2) ≤ 3)
    | exact (by decide : bits (-3) ≤ 3)
    | exact (by decide : bits (-4) ≤ 3)
    | exact (by decide : bits (-5) ≤ 3)

theorem end_path {w : Window} {n : ℕ} {source : ℕ} {out : Answer (List (Vec n))}
    {m : Memory} (entry : EndInput w source out m)
    (sourceLow : w.ptr+3 ≤ source) (sourceHigh : source+(retainedWords out).length ≤ w.hi)
    (room : w.ptr+(answerWords listWords out).length+1 ≤ w.hi)
    (countWidth : bits (retainedLength out : ℤ) ≤ (w.env 0).width)
    (wordWidth : ∀ v ∈ retainedWords out, bits v ≤ (w.env 0).width) :
    ∃ u, Steps w leafEnd m u (endCost (retainedWords out).length) ∧
      SameOutside (footprint w) m u ∧ PacketData w (answerWords listWords out) u := by
  have low := w.above
  have dstHigh : w.ptr+3+(retainedWords out).length ≤ w.hi := by
    cases out <;> simp [retainedWords,answerWords,listWords] at * <;> omega
  obtain ⟨setup,first,whereTo⟩ := setup_path entry.base (by omega)
  have count' := (first 18 (by decide)).trans entry.words
  have input : Copy.Stored (evalBlock endSetup m) source (retainedWords out) := by
    intro i hi
    exact (first _ (by simp; omega)).trans (entry.buffer i hi)
  obtain ⟨v,copy,keep,copied⟩ := Copy.path (by omega) (by omega) sourceHigh dstHigh (Or.inl sourceLow)
    ⟨(first 16 (by decide)).trans entry.src,whereTo,count'⟩ input wordWidth
  have saved (i : ℕ) (h₁ : i ∉ ({13,17} : Finset ℕ))
      (h₂ : i ∉ Copy.writes (w.ptr+3) (retainedWords out).length) : v i = m i :=
    (keep i h₂).trans (first i h₁)
  have b := (saved 0 (by decide) (Copy.reg_outside (by decide) (by omega))).trans entry.base
  have sz := (saved 21 (by decide) (Copy.reg_outside (by decide) (by omega))).trans entry.payloadSize
  obtain ⟨addresses,regs,addr⟩ := end_address_path b sz room (by omega)
  have restore (i : ℕ) (h₁ : i ∉ ({13,17} : Finset ℕ))
      (h₂ : i ∉ Copy.writes (w.ptr+3) (retainedWords out).length)
      (h₃ : i ∉ ({13,14,15,22} : Finset ℕ)) : evalBlock endAddresses v i = m i :=
    (regs i h₃).trans (saved i h₁ h₂)
  have k0 := (regs 0 (by decide)).trans b
  have k1 := (restore 1 (by decide) (Copy.reg_outside (by decide) (by omega)) (by decide)).trans entry.brkReg
  have k2 := (restore 2 (by decide) (Copy.reg_outside (by decide) (by omega)) (by decide)).trans entry.top
  have k5 := (restore 5 (by decide) (Copy.reg_outside (by decide) (by omega)) (by decide)).trans entry.tag
  have k9 := (restore 9 (by decide) (Copy.reg_outside (by decide) (by omega)) (by decide)).trans entry.count
  have k21 := (regs 21 (by decide)).trans sz
  obtain ⟨output,last,brk,len,tag,count⟩ := write_header k0 k1 k21 k5 k9 room (by omega)
    (tag_width out (by omega)) countWidth addr
  have tail : Copy.Stored (evalBlock endStores (evalBlock endAddresses v)) (w.ptr+3) (retainedWords out) := by
    intro i hi
    exact (last _ (by simp [endWrites]; omega)).trans
      ((regs _ (by simp; omega)).trans (copied i hi))
  have frame : SameOutside (footprint w) m _ :=
    (((first.mono (end_in_bank (by decide))).trans (keep.mono (Copy.writes_subset (by omega) dstHigh))).trans
      (regs.mono (end_in_bank (by decide)))).trans
      (last.mono (by intro i hi; simp [endWrites] at hi; simp [footprint]; omega))
  refine ⟨_,?_,frame, end_packet ((last 0 (by simp [endWrites]; omega)).trans k0)
    ((last 1 (by simp [endWrites]; omega)).trans k1) ((last 2 (by simp [endWrites]; omega)).trans k2)
    room brk len tag count tail⟩
  unfold leafEnd endCost
  rw [show 8*(retainedWords out).length+14 =
      endSetup.length+((8*(retainedWords out).length+4)+(endAddresses.length+endStores.length)) by
    simp only [endSetup,endAddresses,endStores,List.length_cons,List.length_nil]
    omega]
  exact setup.seq (copy.seq (addresses.seq output))

end LinftySVP.Layered.Main.Impl.Leaf
