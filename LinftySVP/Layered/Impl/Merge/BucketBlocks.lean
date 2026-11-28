import LinftySVP.Layered.Impl.Merge.BucketLoop

/-! The stores of the four counting-sort passes. Each frame identifies the
exact histogram, offset, or occurrence cells written by this iteration. -/
namespace LinftySVP.Layered.Main.Impl.Merge.Bucket
open Algorithm Structured Kit Words

abbrev clearOps : Ops := [.store 112 12,.add 112 112 13]
abbrev incOps : Ops := [.add 112 110 100,.load 114 112,.add 114 114 13,.store 112 114,.add 113 113 41]
abbrev sumOps : Ops := [.load 115 112,.add 114 114 115,.store 113 114,.add 112 112 13,.add 113 113 13]
abbrev idOps : Ops := [.add 112 60 100,.load 114 112,.sub 114 114 13,.store 112 114,.add 114 61 114,
  .sub 115 111 13,.store 114 115]

private def clearT (p : ℕ) : List Instruction := [.store 112 12 p 0,.add 112 112 13 p 1]
private def incT (p b count addr stride : ℕ) : List Instruction :=
  [.add 112 110 100 p b,.load 114 112 (p+b) count,.add 114 114 13 count 1,
   .store 112 114 (p+b) (count+1),.add 113 113 41 addr stride]
private def sumT (p q acc v : ℕ) : List Instruction :=
  [.load 115 112 p v,.add 114 114 115 acc v,.store 113 114 q (acc+v),
   .add 112 112 13 p 1,.add 113 113 13 q 1]
private def idT (p b ids offset i : ℕ) : List Instruction :=
  [.add 112 60 100 p b,.load 114 112 (p+b) (offset+1),.sub 114 114 13 (offset+1) 1,
   .store 112 114 (p+b) offset,.add 114 61 114 ids offset,.sub 115 111 13 (i+1) 1,
   .store 114 115 (ids+offset) i]

local macro "block_trace" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [Words.valid,Words.replay,Instruction.legal,Instruction.put,Instruction.value,Instruction.dest,
     Finsupp.update_apply,clearT,incT,sumT,idT, *] <;>
  simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_left,ite_eq_right, *] <;>
  (repeat' apply And.intro) <;> first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip)

theorem clear_run {w : Window} {m : Memory} (p : ℕ) (zero : m 12 = 0) (one : m 13 = 1)
    (ptr : m 112 = p) (high : 256 < p) (room : p < w.hi) :
    let z := evalBlock clearOps m
    Steps w (block clearOps) m z 2 ∧ SameOutside ({112,p} : Finset ℕ) m z ∧
      z p = 0 ∧ z 112 = (p+1 : ℕ) := by
  have ok : Words.valid w {112,p} (clearT p) m := by block_trace
  obtain ⟨safe,wr,e⟩ := Words.trace (by change 256 < _; omega) ok
  change evalBlock clearOps m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame wr,by rw [e]; block_trace⟩

theorem increment_run {w : Window} {m : Memory} (p b count row stride : ℕ)
    (hist : m 110 = p) (key : m 100 = b) (stored : m (p+b) = count)
    (pos : m 113 = row) (step : m 41 = stride) (one : m 13 = 1)
    (high : 256 < p) (room : p+b < w.hi) (out : count+1 ≤ w.hi) (rowEnd : row+stride ≤ w.hi) :
    let z := evalBlock incOps m
    Steps w (block incOps) m z 5 ∧ SameOutside ({112,113,114,p+b} : Finset ℕ) m z ∧
      z (p+b) = (count+1 : ℕ) ∧ z 113 = (row+stride : ℕ) := by
  have ok : Words.valid w {112,113,114,p+b} (incT p b count row stride) m := by block_trace
  obtain ⟨safe,wr,e⟩ := Words.trace (by change 256 < _; omega) ok
  change evalBlock incOps m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame wr,by rw [e]; block_trace⟩

theorem sum_run {w : Window} {m : Memory} (p q acc v : ℕ)
    (src : m 112 = p) (dst : m 113 = q) (value : m p = v) (sum : m 114 = acc) (one : m 13 = 1)
    (high : 256 < p) (later : p < q) (room : q < w.hi) (bound : acc+v ≤ w.hi) :
    let z := evalBlock sumOps m
    Steps w (block sumOps) m z 5 ∧ SameOutside ({112,113,114,115,q} : Finset ℕ) m z ∧
      z q = (acc+v : ℕ) ∧ z 114 = (acc+v : ℕ) ∧ z 112 = (p+1 : ℕ) ∧ z 113 = (q+1 : ℕ) := by
  have ok : Words.valid w {112,113,114,115,q} (sumT p q acc v) m := by block_trace
  obtain ⟨safe,wr,e⟩ := Words.trace (by change 256 < _; omega) ok
  change evalBlock sumOps m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame wr,by rw [e]; block_trace⟩

/-- Decrement the bucket's exclusive end before writing ID i. The addresses
are distinct, including when the bucket contains the first or last ID. -/
theorem place_run {w : Window} {m : Memory} (p b idBase offset i : ℕ)
    (starts : m 60 = p) (kb : m 100 = b) (cursor : m (p+b) = (offset+1 : ℕ))
    (pool : m 61 = idBase) (count : m 111 = (i+1 : ℕ)) (one : m 13 = 1)
    (high : 256 < p) (apart : p+b < idBase) (room : idBase+offset < w.hi) (fit : i+1 ≤ w.hi) :
    let z := evalBlock idOps m
    Steps w (block idOps) m z 7 ∧ SameOutside ({112,114,115,p+b,idBase+offset} : Finset ℕ) m z ∧
      z (p+b) = offset ∧ z (idBase+offset) = i := by
  have ok : Words.valid w {112,114,115,p+b,idBase+offset} (idT p b idBase offset i) m := by block_trace
  obtain ⟨safe,wr,e⟩ := Words.trace (by change 256 < _; omega) ok
  change evalBlock idOps m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame wr,by rw [e]; block_trace⟩

end LinftySVP.Layered.Main.Impl.Merge.Bucket
