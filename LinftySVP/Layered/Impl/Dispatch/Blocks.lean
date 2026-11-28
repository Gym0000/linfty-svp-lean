import LinftySVP.Layered.Impl.Dispatch.Code

/-! The marshalling blocks check the actual operands and effective addresses.
Their write sets keep the parent input available across the child call. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Dispatch
open Algorithm Structured Kit

local macro "valid_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) (disch := omega)
    [Merge.Words.valid, Merge.Words.Instruction.legal, Merge.Words.Instruction.dest,
      Merge.Words.Instruction.put, Merge.Words.Instruction.value, Finsupp.update_apply, *] <;>
    (repeat' apply And.intro) <;> first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip))

local macro "read_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) (disch := omega)
    [Merge.Words.replay, Merge.Words.Instruction.put, Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value, Finsupp.update_apply] <;> (repeat' apply And.intro) <;>
    first | rfl | omega | (push_cast; ring) | ((repeat' split) <;> omega) | skip))

def lengthOp (small : Bool) : Named.Op (Fin 256) :=
  if small then .const 42 3 else .load 42 0

theorem prepare_head {w : Window} {m : Memory} {P G C k : ℕ} (small : Bool)
    (high : 257 < P) (order : P < G) (apart : G < C-1) (room : C+k+1 ≤ w.hi)
    (base : m 0 = P) (brk : m 1 = 257) (oldBreak : m 257 = G)
    (child : m 64 = C) (zero : m 12 = 0) (one : m 13 = 1)
    (length : if small then k = 3 else m P = k) :
    let ops := lengthOp small :: prepareHead
    let u := evalBlock ops m
    Steps w (block ops) m u 8 ∧ SameOutside {42,92,G,94,C-1,16,17,18} m u ∧
      u G = C ∧ u (C-1) = P ∧ u 42 = k ∧ Leaf.Copy.Cursor u (P+1) (C+1) k := by
  let size : Merge.Words.Instruction := if small then .lit 42 3 else .load 42 0 P k
  let tr : List Merge.Words.Instruction :=
    [size,.load 92 1 257 G,.store 92 64 G C,.sub 94 64 13 C 1,.store 94 0 (C-1) P,
      .add 16 0 13 P 1,.add 17 64 13 C 1,.add 18 42 12 k 0]
  have ok : Merge.Words.valid w {42,92,G,94,C-1,16,17,18} tr m := by
    cases small
    · simp only [Bool.false_eq_true, if_false] at length
      simp only [tr,size,Bool.false_eq_true,if_false]; valid_words
    · simp only [if_true] at length
      subst k
      simp only [tr,size,if_true]; valid_words
  obtain ⟨safe,wr,ev⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  have code_eq : tr.map Merge.Words.Instruction.op = lengthOp small :: prepareHead := by
    cases small <;> rfl
  rw [code_eq] at safe wr ev
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [ev]
  cases small
  · refine ⟨?_,?_,?_,⟨?_,?_,?_⟩⟩ <;> simp only [tr,size,Bool.false_eq_true,if_false] <;> read_words
  · simp only [if_true] at length
    subst k
    refine ⟨?_,?_,?_,⟨?_,?_,?_⟩⟩ <;> simp only [tr,size,if_true] <;> read_words

theorem prepare_tail {w : Window} {m : Memory} {C k : ℕ}
    (high : 257 < C) (room : C+k+1 ≤ w.hi) (child : m 64 = C)
    (length : m 42 = k) (zero : m 12 = 0) (one : m 13 = 1) (brk : m 1 = 257) :
    let u := evalBlock prepareTail m
    Steps w (block prepareTail) m u 6 ∧ SameOutside {C,94,257,7,8} m u ∧
      u C = k ∧ u 257 = (C+k+1 : ℕ) ∧ u 7 = C ∧ u 8 = 0 := by
  let tr : List Merge.Words.Instruction :=
    [.store 64 42 C k,.add 94 64 42 C k,.add 94 94 13 (C+k) 1,
      .store 1 94 257 (C+k+1),.add 7 64 12 C 0,.lit 8 0]
  have ok : Merge.Words.valid w {C,94,257,7,8} tr m := by
    simp only [tr]; valid_words
  obtain ⟨safe,wr,ev⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock prepareTail m = _ at ev
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [ev]; simp only [tr]; read_words

theorem receive_head {w : Window} {m : Memory} {P G C k n : ℕ}
    (gap : G = P+k+1) (high : 257 < P) (order : G < C) (room : C+1 ≤ w.hi)
    (dim : 2*n ≤ k) (base : m 0 = P) (length : m P = k) (rank : m (P+1) = n)
    (child : m G = C) :
    let u := evalBlock receiveHead m
    Steps w (block receiveHead) m u 13 ∧ SameOutside {12,13,14,92,93,81,40,42,18,16,17} m u ∧
      Leaf.Copy.Cursor u (C+1) (P+1) (2*n) ∧ u 42 = (2*n : ℕ) ∧ u 13 = 1 := by
  subst G
  let tr : List Merge.Words.Instruction :=
    [.lit 12 0,.lit 13 1,.lit 14 2,.load 92 0 P k,.add 92 92 0 k P,.add 92 92 13 (k+P) 1,
      .load 93 92 (P+k+1) C,.add 81 0 13 P 1,.load 40 81 (P+1) n,.mul 42 40 14 n 2,
      .add 18 42 12 (n*2) 0,.add 16 93 13 C 1,.add 17 0 13 P 1]
  have ok : Merge.Words.valid w {12,13,14,92,93,81,40,42,18,16,17} tr m := by
    simp only [tr]; valid_words
  obtain ⟨safe,wr,ev⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock receiveHead m = _ at ev
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [ev]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [tr] <;> read_words

end LinftySVP.Layered.Main.Impl.Dispatch
