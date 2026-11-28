import LinftySVP.Layered.Impl.Leaf.Copy

/-! Consume the result of one proposal. A kept occurrence is copied from its
saved buffer, a rejected proposal only advances the counter, and a negative
tag ends the loop. The three copy descriptor words follow the live spill
prefix read by leafLimitReceive. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Next

open Algorithm Structured Model Kit

abbrev Outcome := Answer (Option (List ℤ))

def status : Outcome → ℤ
  | .ok none => 1
  | .ok (some _) => 0
  | .error e => -((e.ctorIdx+1 : ℕ) : ℤ)

private def signOps : Ops := [.const 13 0, .sub 14 13 5]

private def seekOps : Ops :=
  [.const 13 1, .load 12 0, .add 12 12 13, .add 12 0 12, .const 14 3, .add 12 12 14]
private def readOps : Ops := [.load 16 12, .add 12 12 13, .load 17 12, .add 12 12 13, .load 18 12]

private def appendText : Text :=
  .seq (block seekOps) (.seq (block readOps) (.seq Copy.code (.atom (.add 9 9 13))))

private def advanceOps : Ops := [.const 13 1, .sub 4 4 13, .const 5 0]

def code : Text := .seq (block signOps) (.ifPos 14 (.atom (.const 4 0))
  (.seq (.ifPos 5 .skip appendText) (block advanceOps)))

structure Pending (w : Window) (payloadSize src dst : ℕ) (xs : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  header : m w.ptr = payloadSize
  descriptor : w.ptr+payloadSize+6 < w.hi
  source : m (w.ptr+payloadSize+4) = src
  dest : m (w.ptr+payloadSize+5) = dst
  count : m (w.ptr+payloadSize+6) = xs.length
  sourceLow : w.ptr ≤ src
  sourceHigh : src+xs.length ≤ w.hi
  destLow : w.ptr+payloadSize+7 ≤ dst
  destHigh : dst+xs.length ≤ w.hi
  separate : src+xs.length ≤ dst
  data : Copy.Stored m src xs
  widths : ∀ z ∈ xs, bits z ≤ (w.env 0).width

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "next_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    signOps,seekOps,readOps,advanceOps,evalBlock,safeBlock,safeOp,writesIn,
    Named.Op.lower,bankAddr,Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,
    Finsupp.update_apply, List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem seek {w : Window} {m : Memory} {p : ℕ}
    (base : m 0 = w.ptr) (header : m w.ptr = p) (room : w.ptr+p+6 < w.hi) :
    let u := evalBlock seekOps m
    Steps w (block seekOps) m u 6 ∧ SameOutside {12,13,14} m u ∧
      u 12 = (w.ptr+p+4 : ℕ) ∧ u 13 = 1 := by
  have lo := w.above
  have w0 := address_word (w := w) (show w.ptr ≤ w.hi by omega)
  have w1 := address_word (w := w) (show p ≤ w.hi by omega)
  have w2 := address_word (w := w) (show p+1 ≤ w.hi by omega)
  have w3 := address_word (w := w) (show w.ptr+p+1 ≤ w.hi by omega)
  have one : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have three : bits 3 ≤ (w.env 0).width := address_word (w := w) (show 3 ≤ w.hi by omega)
  have notReg : w.ptr ≠ 13 := by omega
  refine ⟨Steps.block _ (by next_eval), evalBlock_frame (by next_eval), ?_, ?_⟩ <;> next_eval

private theorem read_descriptor {w : Window} {m : Memory} {p src dst count : ℕ}
    (base : m 12 = p) (one : m 13 = 1) (hi : p+2 < w.hi) (lo : 257 < p)
    (s : m p = src) (t : m (p+1) = dst) (k : m (p+2) = count)
    (hs : src ≤ w.hi) (ht : dst ≤ w.hi) (hk : count ≤ w.hi) :
    let u := evalBlock readOps m
    Steps w (block readOps) m u 5 ∧ SameOutside {12,16,17,18} m u ∧
      Copy.Cursor u src dst count := by
  have wp := address_word (w := w) (show p ≤ w.hi by omega)
  have w1 := address_word (w := w) (show p+1 ≤ w.hi by omega)
  have w2 := address_word (w := w) hi.le
  have w3 := address_word (w := w) hs
  have w4 := address_word (w := w) ht
  have w5 := address_word (w := w) hk
  have wo : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have ap : (p : ℤ)+1 = (p+1 : ℕ) := by omega
  have at2 : ((p+1 : ℕ) : ℤ)+1 = (p+2 : ℕ) := by omega
  have n12a : p+1 ≠ 12 := by omega
  have n12b : p+2 ≠ 12 := by omega
  have n16a : p+1 ≠ 16 := by omega
  have n16b : p+2 ≠ 16 := by omega
  have n17 : p+2 ≠ 17 := by omega
  have frame : writesIn ({12,16,17,18} : Finset ℕ) readOps m := by next_eval
  refine ⟨Steps.block _ (by next_eval),evalBlock_frame frame,⟨?_,?_,?_⟩⟩ <;> next_eval

private theorem layout_keep {w : Window} {m u : Memory} {plen s t : ℕ} {xs : List ℤ}
    {D : Finset ℕ} (frame : SameOutside D m u) (inside : D ⊆ Finset.range 258)
    (ptr : 0 ∉ D) (p : Pending w plen s t xs m) :
    Pending w plen s t xs u := by
  have lo := w.above
  have agree (i : ℕ) (hi : 257 < i) : u i = m i :=
    frame i (fun h => (Nat.not_lt_of_ge (by omega)) (Finset.mem_range.mp (inside h)))
  exact ⟨(frame 0 ptr).trans p.base,(agree _ lo).trans p.header,p.descriptor,
    (agree _ (by omega)).trans p.source,(agree _ (by omega)).trans p.dest,
    (agree _ (by omega)).trans p.count,p.sourceLow,p.sourceHigh,p.destLow,p.destHigh,
    p.separate,fun i hi => (agree _ (by have := p.sourceLow; omega)).trans (p.data i hi),p.widths⟩

private theorem advance {w : Window} {m : Memory} {left : ℕ} (h : 0 < left)
    (reg : m 4 = left) (bound : bits (left : ℤ) ≤ (w.env 0).width) (hi : 257 < w.hi) :
    let u := evalBlock advanceOps m
    Steps w (block advanceOps) m u 3 ∧ SameOutside {4,5,13} m u ∧
      u 4 = (left-1 : ℕ) ∧ u 5 = 0 := by
  have one : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have zero : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have frame : writesIn ({4,5,13} : Finset ℕ) advanceOps m := by next_eval
  refine ⟨Steps.block _ (by next_eval),evalBlock_frame frame,?_,?_⟩ <;> next_eval

private theorem sign {w : Window} {m : Memory} {z : ℤ} (reg : m 5 = z)
    (bound : bits z ≤ (w.env 0).width) (hi : 257 < w.hi) :
    let u := evalBlock signOps m
    Steps w (block signOps) m u 2 ∧ SameOutside {13,14} m u ∧ u 14 = -z := by
  have zero : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have frame : writesIn ({13,14} : Finset ℕ) signOps m := by next_eval
  refine ⟨Steps.block _ (by next_eval),evalBlock_frame frame,?_⟩
  next_eval

def resultLen (len : ℕ) : Outcome → ℕ
  | .ok (some _) => len+1
  | _ => len

def resultTag : Outcome → ℤ
  | .ok _ => 0
  | .error e => status (.error e)

def resultRemaining (left : ℕ) : Outcome → ℕ
  | .ok _ => left-1
  | .error _ => 0

def cost : Outcome → ℕ
  | .error _ => 4
  | .ok none => 9
  | .ok (some xs) => 27+8*xs.length

theorem retained_append {m u : Memory} {base : ℕ} {n : ℕ} {xs : List (Vec n)} {v : Vec n}
    (above : 257 < base) (data : Copy.Stored m base (xs.flatMap wordsV))
    (append : Copy.Stored u (base+(xs.flatMap wordsV).length) (wordsV v))
    (before : ∀ i, 257 < i → i < base+(xs.flatMap wordsV).length → u i = m i) :
    Copy.Stored u base ((xs++[v]).flatMap wordsV) := by
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  intro i hi
  let prefixWords := xs.flatMap wordsV
  by_cases old : i < prefixWords.length
  · exact (before (base+i) (by omega) (Nat.add_lt_add_left old base)).trans
      ((data i old).trans (List.getElem_append_left old).symm)
  · have later : prefixWords.length ≤ i := by omega
    have lt : i-prefixWords.length < (wordsV v).length := by
      simp only [List.length_append] at hi
      change i < prefixWords.length+(wordsV v).length at hi
      omega
    have h := append (i-prefixWords.length) lt
    change u ((base+prefixWords.length)+(i-prefixWords.length)) = (wordsV v)[i-prefixWords.length]'lt at h
    rw [Nat.add_assoc, Nat.add_sub_of_le later] at h
    exact h.trans (List.getElem_append_right later).symm

end LinftySVP.Layered.Main.Impl.Leaf.Next
