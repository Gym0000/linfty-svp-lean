import LinftySVP.Layered.Impl.Amplify.Code

/-! Straight-line blocks of C13 and C14 over abstract addresses. Each lemma
fixes the read cells by hypotheses and returns the written registers and
cells; the remaining memory is unchanged outside the listed write set. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit

local macro "words_valid" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) (disch := omega)
      [Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.dest,
       Merge.Words.Instruction.put,Merge.Words.Instruction.value,Finsupp.update_apply, *] <;>
    (repeat' apply And.intro) <;> first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip))

local macro "words_read" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) (disch := omega) [Merge.Words.replay,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,
    Finsupp.update_apply] <;> (repeat' apply And.intro) <;> first | rfl | omega | (push_cast; ring) | ((repeat' split) <;> omega) | skip))

local macro "signed_valid" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) (disch := omega)
      [Merge.Signed.valid,Merge.Signed.Line.allowed,Merge.Signed.Line.dest,Merge.Signed.Line.put,
       Merge.Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply, *] <;>
    (repeat' apply And.intro) <;> first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip))

local macro "signed_read" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) (disch := omega) [Merge.Signed.replay,
    Merge.Signed.Line.put,Merge.Signed.Line.dest,Merge.Signed.Line.value,
    Layered.Refines.Arithmetic.eval,Finsupp.update_apply] <;> (repeat' apply And.intro) <;>
    first | rfl | omega | ((repeat' split) <;> omega) | skip))

/-- Common head: constants, `G = P+L+1`, `C = mem[G]`, `n = mem[P+1]`. -/
structure HeadIn (w : Window) (m : Memory) (P L G C n : ℕ) : Prop where
  gap : G = P+L+1
  above : 257 < P
  order : G+3 < C
  room : C+1 ≤ w.hi
  small : 2*n ≤ L
  base : m 0 = P
  len : m P = L
  dim : m (P+1) = n
  child : m G = C

theorem next_head {w : Window} {m : Memory} {P L G C n : ℕ} (h : HeadIn w m P L G C n) :
    let u := evalBlock nextHead m
    Steps w (block nextHead) m u 13 ∧ SameOutside {12,13,14,15,92,93,81,40,18,16,17} m u ∧
      u 16 = (C+1 : ℕ) ∧ u 17 = (G+3 : ℕ) ∧ u 18 = (2*n : ℕ) ∧ u 92 = G ∧ u 13 = 1 ∧ u 14 = 2 := by
  obtain ⟨hG,above,order,room,small,base,len,dim,child⟩ := h
  subst hG
  let tr : List Merge.Words.Instruction := [.lit 12 0,.lit 13 1,.lit 14 2,.lit 15 3,
    .load 92 0 P L,.add 92 92 0 L P,.add 92 92 13 (L+P) 1,.load 93 92 (P+L+1) C,.add 81 0 13 P 1,
    .load 40 81 (P+1) n,.mul 18 40 14 n 2,.add 16 93 13 C 1,.add 17 92 15 (P+L+1) 3]
  have ok : Merge.Words.valid w {12,13,14,15,92,93,81,40,18,16,17} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock nextHead m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

theorem next_tail {w : Window} {m : Memory} {G : ℕ} {p x : ℤ} (r92 : m 92 = G) (r13 : m 13 = 1)
    (r14 : m 14 = 2) (rp : m (G+2) = p) (rx : m (G+1) = x) (above : 257 < G) (room : G+2 < w.hi)
    (wp : bits p ≤ (w.env 0).width) (wpp : bits (p+p) ≤ (w.env 0).width)
    (wx : bits x ≤ (w.env 0).width) :
    let u := evalBlock nextTail m
    Steps w (block nextTail) m u 7 ∧ SameOutside {94,95,96,97,4,G+2} m u ∧
      u 4 = x-(p+p) ∧ u (G+2) = p+p := by
  have wG : bits (G : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have wG1 : bits ((G : ℤ)+1) ≤ (w.env 0).width := by
    exact_mod_cast Merge.Rank.address_word w (show G+1 ≤ w.hi by omega)
  have wG2 : bits ((G : ℤ)+2) ≤ (w.env 0).width := by
    exact_mod_cast Merge.Rank.address_word w (show G+2 ≤ w.hi by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (show 2 ≤ w.hi by omega)
  let tr : List Merge.Signed.Line := [.add 94 92 14 G 2,.load 95 94 (G+2) p,.add 95 95 95 p p,
    .store 94 95 (G+2) (p+p),.add 96 92 13 G 1,.load 97 96 (G+1) x,.sub 4 97 95 x (p+p)]
  have ok : Merge.Signed.valid w {94,95,96,97,4,G+2} tr m := by
    simp only [tr]; signed_valid
  obtain ⟨safe,wr,e⟩ := Merge.Signed.trace (by omega) ok
  change evalBlock nextTail m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; signed_read

/-- Stage the basic packet: backlink and copy cursor. -/
theorem round_head {w : Window} {m : Memory} {P L G C : ℕ} (hG : G = P+L+1) (above : 257 < P)
    (order : G < C) (room : C+L+1 ≤ w.hi) (base : m 0 = P) (len : m P = L) (child : m G = C) :
    let u := evalBlock roundHead m
    Steps w (block roundHead) m u 12 ∧ SameOutside {12,13,92,93,94,16,17,18,C-1} m u ∧
      u 16 = P ∧ u 17 = C ∧ u 18 = (L+1 : ℕ) ∧ u 93 = C ∧ u 12 = 0 ∧ u 13 = 1 ∧ u (C-1) = P := by
  subst hG
  let tr : List Merge.Words.Instruction := [.lit 12 0,.lit 13 1,.load 92 0 P L,.add 92 92 0 L P,
    .add 92 92 13 (L+P) 1,.load 93 92 (P+L+1) C,.sub 94 93 13 C 1,.store 94 0 (C-1) P,
    .add 16 0 12 P 0,.add 17 93 12 C 0,.load 18 0 P L,.add 18 18 13 L 1]
  have ok : Merge.Words.valid w {12,13,92,93,94,16,17,18,C-1} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock roundHead m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

theorem round_tail {w : Window} {m : Memory} {P L C : ℕ} (above : 257 < P) (lower : P < C)
    (room : C+L+1 ≤ w.hi) (base : m 0 = P) (len : m P = L) (r93 : m 93 = C) (r12 : m 12 = 0)
    (r13 : m 13 = 1) (brk : m 1 = 257) :
    let u := evalBlock roundTail m
    Steps w (block roundTail) m u 6 ∧ SameOutside {95,257,7,8} m u ∧
      u 257 = (C+L+1 : ℕ) ∧ u 7 = C ∧ u 8 = 0 := by
  let tr : List Merge.Words.Instruction := [.load 95 0 P L,.add 95 95 93 L C,.add 95 95 13 (L+C) 1,
    .store 1 95 257 (L+C+1),.add 7 93 12 C 0,.lit 8 0]
  have ok : Merge.Words.valid w {95,257,7,8} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock roundTail m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

/-- Update packet: registers for the three copies and the header. -/
theorem upd_head {w : Window} {m : Memory} {P L G C n : ℕ} (h : HeadIn w m P L G C n)
    (room : C+2*(n*n)+4*n+3 ≤ w.hi) :
    let u := evalBlock updHead m
    Steps w (block updHead) m u 18 ∧ SameOutside {12,13,14,15,92,93,81,40,41,42,16,17,18} m u ∧
      u 16 = (C+1 : ℕ) ∧ u 17 = (C+1+2+2*(n*n)+2*n : ℕ) ∧ u 18 = (2*n : ℕ) ∧ u 92 = G ∧
      u 93 = C ∧ u 41 = (2*(n*n) : ℕ) ∧ u 42 = (2*n : ℕ) ∧ u 12 = 0 ∧ u 13 = 1 ∧ u 14 = 2 ∧ u 15 = 3 := by
  obtain ⟨hG,above,order,room',small,base,len,dim,child⟩ := h
  subst hG
  let tr : List Merge.Words.Instruction := [.lit 12 0,.lit 13 1,.lit 14 2,.lit 15 3,
    .load 92 0 P L,.add 92 92 0 L P,.add 92 92 13 (L+P) 1,.load 93 92 (P+L+1) C,.add 81 0 13 P 1,
    .load 40 81 (P+1) n,.mul 41 40 40 n n,.mul 41 41 14 (n*n) 2,.mul 42 40 14 n 2,.add 16 93 13 C 1,
    .add 17 16 14 (C+1) 2,.add 17 17 41 (C+1+2) (n*n*2),.add 17 17 42 (C+1+2+n*n*2) (n*2),
    .add 18 42 12 (n*2) 0]
  have ok : Merge.Words.valid w {12,13,14,15,92,93,81,40,41,42,16,17,18} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock updHead m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

theorem upd_basis {w : Window} {m : Memory} {P C k : ℕ} (base : m 0 = P) (r13 : m 13 = 1)
    (r14 : m 14 = 2) (r93 : m 93 = C) (r41 : m 41 = k) (above : 257 < P) (room : C+2 ≤ w.hi)
    (kr : k+1 ≤ w.hi) (pr : P+1 ≤ w.hi) :
    let u := evalBlock updBasis m
    Steps w (block updBasis) m u 3 ∧ SameOutside {16,17,18} m u ∧
      u 16 = (P+1 : ℕ) ∧ u 17 = (C+2 : ℕ) ∧ u 18 = (k+1 : ℕ) := by
  let tr : List Merge.Words.Instruction := [.add 16 0 13 P 1,.add 17 93 14 C 2,.add 18 41 13 k 1]
  have ok : Merge.Words.valid w {16,17,18} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock updBasis m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

theorem upd_best {w : Window} {m : Memory} {G C k t : ℕ} (r92 : m 92 = G) (r93 : m 93 = C)
    (r12 : m 12 = 0) (r13 : m 13 = 1) (r14 : m 14 = 2) (r15 : m 15 = 3) (r41 : m 41 = k) (r42 : m 42 = t)
    (above : 257 < G) (room : C+2+k+1 ≤ w.hi) (gr : G+3 ≤ w.hi) (tr' : t ≤ w.hi) :
    let u := evalBlock updBest m
    Steps w (block updBest) m u 5 ∧ SameOutside {16,17,18} m u ∧
      u 16 = (G+3 : ℕ) ∧ u 17 = (C+2+k+1 : ℕ) ∧ u 18 = t := by
  let tr : List Merge.Words.Instruction := [.add 16 92 15 G 3,.add 17 93 14 C 2,.add 17 17 41 (C+2) k,
    .add 17 17 13 (C+2+k) 1,.add 18 42 12 t 0]
  have ok : Merge.Words.valid w {16,17,18} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock updBest m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

theorem upd_tail {w : Window} {m : Memory} {C k t : ℕ} (r93 : m 93 = C) (r12 : m 12 = 0)
    (r13 : m 13 = 1) (r14 : m 14 = 2) (r41 : m 41 = k) (r42 : m 42 = t) (brk : m 1 = 257)
    (above : 257 < C) (room : C+(k+2+t*2)+1 ≤ w.hi) :
    let u := evalBlock updTail m
    Steps w (block updTail) m u 11 ∧ SameOutside {94,95,96,97,C,C+1,257,7,8} m u ∧
      u C = (k+2+t*2 : ℕ) ∧ u (C+1) = 1 ∧ u 257 = (C+(k+2+t*2)+1 : ℕ) ∧ u 7 = C ∧ u 8 = 0 := by
  let N := k+2+t*2
  let tr : List Merge.Words.Instruction := [.add 94 41 14 k 2,.mul 95 42 14 t 2,.add 94 94 95 (k+2) (t*2),
    .store 93 94 C N,.add 96 93 13 C 1,.store 96 13 (C+1) 1,.add 97 93 94 C N,.add 97 97 13 (C+N) 1,
    .store 1 97 257 (C+N+1),.add 7 93 12 C 0,.lit 8 0]
  have ok : Merge.Words.valid w {94,95,96,97,C,C+1,257,7,8} tr m := by
    simp only [tr,N]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock updTail m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr,N]; words_read

/-- Publication: the copy cursor, then the header and the new break. -/
theorem end_head {w : Window} {m : Memory} {P L G n : ℕ} (hG : G = P+L+1) (above : 257 < P)
    (room : G+3 ≤ w.hi) (small : 2*n ≤ L) (base : m 0 = P) (len : m P = L) (dim : m (P+1) = n) :
    let u := evalBlock endHead m
    Steps w (block endHead) m u 13 ∧ SameOutside {12,13,14,15,92,81,40,42,18,16,17} m u ∧
      u 16 = (G+3 : ℕ) ∧ u 17 = (P+1 : ℕ) ∧ u 18 = (2*n : ℕ) ∧ u 42 = (2*n : ℕ) ∧ u 13 = 1 := by
  subst hG
  let tr : List Merge.Words.Instruction := [.lit 12 0,.lit 13 1,.lit 14 2,.lit 15 3,
    .load 92 0 P L,.add 92 92 0 L P,.add 92 92 13 (L+P) 1,.add 81 0 13 P 1,.load 40 81 (P+1) n,
    .mul 42 40 14 n 2,.add 18 42 12 (n*2) 0,.add 16 92 15 (L+P+1) 3,.add 17 0 13 P 1]
  have ok : Merge.Words.valid w {12,13,14,15,92,81,40,42,18,16,17} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock endHead m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

theorem end_tail {w : Window} {m : Memory} {P k : ℕ} (base : m 0 = P) (r42 : m 42 = k)
    (r13 : m 13 = 1) (brk : m 1 = 257) (above : 257 < P) (room : P+k+1 ≤ w.hi) :
    let u := evalBlock endTail m
    Steps w (block endTail) m u 4 ∧ SameOutside {P,94,257} m u ∧ u P = k ∧ u 257 = (P+k+1 : ℕ) := by
  let tr : List Merge.Words.Instruction := [.store 0 42 P k,.add 94 0 42 P k,.add 94 94 13 (P+k) 1,
    .store 1 94 257 (P+k+1)]
  have ok : Merge.Words.valid w {P,94,257} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock endTail m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

/-- Start: constants and the dimension. -/
theorem start_head {w : Window} {m : Memory} {P n : ℕ} (above : 257 < P) (room : P+2 ≤ w.hi)
    (nr : n ≤ w.hi) (base : m 0 = P) (dim : m (P+1) = n) :
    let u := evalBlock startHead m
    Steps w (block startHead) m u 6 ∧ SameOutside {12,13,14,15,81,40} m u ∧
      u 12 = 0 ∧ u 13 = 1 ∧ u 14 = 2 ∧ u 15 = 3 ∧ u 40 = n := by
  let tr : List Merge.Words.Instruction := [.lit 12 0,.lit 13 1,.lit 14 2,.lit 15 3,
    .add 81 0 13 P 1,.load 40 81 (P+1) n]
  have ok : Merge.Words.valid w {12,13,14,15,81,40} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change evalBlock startHead m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

theorem count_zero {w : Window} {m : Memory} (room : 256 < w.hi) :
    let u := evalBlock [.const 58 0] m
    Steps w (block [.const 58 0]) m u 1 ∧ SameOutside {58} m u ∧ u 58 = 0 := by
  let tr : List Merge.Words.Instruction := [.lit 58 0]
  have ok : Merge.Words.valid w {58} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace room ok
  change evalBlock [.const 58 0] m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

theorem start_save {w : Window} {m : Memory} {n : ℕ} (r40 : m 40 = n) (r14 : m 14 = 2)
    (room : 256 < w.hi) (nr : n ≤ w.hi) :
    let u := evalBlock startSave m
    Steps w (block startSave) m u 1 ∧ SameOutside {90} m u ∧ u 90 = (n+2 : ℕ) := by
  let tr : List Merge.Words.Instruction := [.add 90 40 14 n 2]
  have ok : Merge.Words.valid w {90} tr m := by
    simp only [tr]; words_valid
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace room ok
  change evalBlock startSave m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; words_read

/-- Store the child pointer, `X` and `1` in the gap; cursor for the incumbent. -/
theorem start_store {w : Window} {m : Memory} {G C n : ℕ} {x : ℤ} (brk : m 1 = 257) (r257 : m 257 = G)
    (r64 : m 64 = C) (r91 : m 91 = x) (r13 : m 13 = 1) (r14 : m 14 = 2) (r40 : m 40 = n)
    (above : 257 < G) (small : 2*n ≤ G) (room : G+3 ≤ w.hi) (cr : C ≤ w.hi)
    (wx : bits x ≤ (w.env 0).width) :
    let u := evalBlock startStore m
    Steps w (block startStore) m u 9 ∧ SameOutside {92,93,17,18,16,G,G+1,G+2} m u ∧
      u G = C ∧ u (G+1) = x ∧ u (G+2) = 1 ∧ u 16 = (G-2*n : ℕ) ∧ u 17 = (G+3 : ℕ) ∧
      u 18 = (2*n : ℕ) := by
  have wG : bits (G : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have wG1 : bits ((G : ℤ)+1) ≤ (w.env 0).width := by
    exact_mod_cast Merge.Rank.address_word w (show G+1 ≤ w.hi by omega)
  have wG2 : bits ((G : ℤ)+1+1) ≤ (w.env 0).width := by
    exact_mod_cast Merge.Rank.address_word w (show G+1+1 ≤ w.hi by omega)
  have wC : bits (C : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w cr
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (show 2 ≤ w.hi by omega)
  have wn : bits (n : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (show n ≤ w.hi by omega)
  have w2n : bits ((n : ℤ)*2) ≤ (w.env 0).width := by
    exact_mod_cast Merge.Rank.address_word w (show n*2 ≤ w.hi by omega)
  let tr : List Merge.Signed.Line := [.load 92 1 257 G,.store 92 64 G C,.add 93 92 13 G 1,
    .store 93 91 (G+1) x,.add 93 93 13 ((G : ℤ)+1) 1,.store 93 13 (G+1+1) 1,.add 17 93 13 ((G : ℤ)+1+1) 1,
    .mul 18 40 14 n 2,.sub 16 92 18 G ((n : ℤ)*2)]
  have ok : Merge.Signed.valid w {92,93,17,18,16,G,G+1,G+2} tr m := by
    simp only [tr]; signed_valid
  obtain ⟨safe,wr,e⟩ := Merge.Signed.trace (by omega) ok
  change evalBlock startStore m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; signed_read

theorem start_guard {w : Window} {m : Memory} {x : ℤ} (r91 : m 91 = x) (r13 : m 13 = 1)
    (room : 256 < w.hi) (wx : bits x ≤ (w.env 0).width) :
    let u := evalBlock startGuard m
    Steps w (block startGuard) m u 1 ∧ SameOutside {4} m u ∧ u 4 = x-1 := by
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
  let tr : List Merge.Signed.Line := [.sub 4 91 13 x 1]
  have ok : Merge.Signed.valid w {4} tr m := by
    simp only [tr]; signed_valid
  obtain ⟨safe,wr,e⟩ := Merge.Signed.trace room ok
  change evalBlock startGuard m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp only [tr]; signed_read

end LinftySVP.Layered.Main.Impl.Amplify
