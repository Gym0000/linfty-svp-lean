import LinftySVP.Layered.Impl.Merge.BucketBlocks
import LinftySVP.Layered.Impl.Merge.BucketPlan

/-! Address ranges and initialized registers for the histogram, exclusive
ends, and backwards stable scatter. -/
namespace LinftySVP.Layered.Main.Impl.Merge.Bucket
open Algorithm Structured Kit Words Model Moments

structure Layout (w : Window) (n M : ℕ) where
  rows : ℕ
  hist : ℕ
  above : 256 < rows
  apart : rows+2*n*M ≤ hist
  room : hist+3^n+3^n+M ≤ w.hi

def Layout.starts {w n M} (l : Layout w n M) := l.hist+3^n
def Layout.pool {w n M} (l : Layout w n M) := l.starts+3^n

structure Source {w : Window} {n} (r : Key.Radius) (Y : OccurrenceList (Vec n))
    (l : Layout w n Y.length) (m : Memory) : Prop where
  constants : Key.Constants m r
  dim : m 40 = n
  stride : m 41 = (2*n : ℕ)
  cap : m 42 = (3^n : ℕ)
  data : m 57 = l.rows
  count : m 58 = Y.length
  starts : m 60 = l.starts
  pool : m 61 = l.pool
  pair : ∀ i : Y.ID, Key.Row m (l.rows+2*n*i.val) (Y.value i)

theorem Source.transfer {w n r Y} {l : Layout w n Y.length} {m z : Memory}
    (s : Source r Y l m) {p k} (hp : l.hist ≤ p) (fr : SameOutside (touched p k) m z) : Source r Y l z := by
  have lo := l.above
  have sep := l.apart
  have keep (i : ℕ) (hi : i < 256) (outside : i ∉ regs) := keep_reg fr (by omega) hi outside
  obtain ⟨zc,one,two,three,num,den⟩ := s.constants
  refine ⟨⟨(keep 12 (by decide) (by decide)).trans zc,(keep 13 (by decide) (by decide)).trans one,
    (keep 14 (by decide) (by decide)).trans two,(keep 15 (by decide) (by decide)).trans three,
    (keep 53 (by decide) (by decide)).trans num,(keep 54 (by decide) (by decide)).trans den⟩,
    (keep 40 (by decide) (by decide)).trans s.dim,(keep 41 (by decide) (by decide)).trans s.stride,
    (keep 42 (by decide) (by decide)).trans s.cap,(keep 57 (by decide) (by decide)).trans s.data,
    (keep 58 (by decide) (by decide)).trans s.count,(keep 60 (by decide) (by decide)).trans s.starts,
    (keep 61 (by decide) (by decide)).trans s.pool,?_⟩
  intro i j
  have stop := Nat.mul_le_mul_left (2*n) i.isLt
  rw [Nat.mul_succ] at stop
  have jn := j.isLt
  exact ⟨(fr _ (heap_fixed (by omega) (.inl (by omega)))).trans (s.pair i j).num,
    (fr _ (heap_fixed (by omega) (.inl (by omega)))).trans (s.pair i j).den⟩

abbrev clearHead : Ops := [.sub 110 60 42,Machine.mov 111 42,Machine.mov 112 110]
abbrev histHead : Ops := [Machine.mov 111 58,Machine.mov 113 57]
abbrev sumHead : Ops := [Machine.mov 111 42,Machine.mov 112 110,Machine.mov 113 60,.const 114 0]
abbrev scatterHead : Ops := [Machine.mov 111 58,.mul 113 58 41,.add 113 113 57]

local macro "check_head" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [Words.valid,Words.replay,Instruction.legal,Instruction.put,Instruction.value,Instruction.dest,
      Finsupp.update_apply,regs, *] <;> (repeat' apply And.intro) <;> first | trivial | omega | rfl | skip)

theorem clear_head {w : Window} {m : Memory} (h C : ℕ)
    (upper : h+C ≤ w.hi) (high : 256 < h) (zero : m 12 = 0)
    (cap : m 42 = C) (start : m 60 = (h+C : ℕ)) :
    let u := evalBlock clearHead m
    Steps w (block clearHead) m u 3 ∧ SameOutside regs m u ∧
      u 110 = h ∧ u 111 = C ∧ u 112 = h := by
  let t : List Instruction := [.sub 110 60 42 (h+C) C,.add 111 42 12 C 0,.add 112 110 12 h 0]
  have v : Words.valid w regs t m := by dsimp [t]; check_head
  obtain ⟨safe,f,e⟩ := Words.trace (by change 256 < _; omega) v
  change evalBlock clearHead m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame f,by rw [e]; dsimp [t]; check_head⟩

theorem hist_head {w : Window} {m : Memory} (M p : ℕ)
    (bound : M ≤ w.hi) (high : 256 < p) (room : p ≤ w.hi)
    (zero : m 12 = 0) (count : m 58 = M) (ptr : m 57 = p) :
    let u := evalBlock histHead m
    Steps w (block histHead) m u 2 ∧ SameOutside ({111,113} : Finset ℕ) m u ∧
      u 111 = M ∧ u 113 = p := by
  let t : List Instruction := [.add 111 58 12 M 0,.add 113 57 12 p 0]
  have v : Words.valid w {111,113} t m := by dsimp [t]; check_head
  obtain ⟨safe,f,e⟩ := Words.trace (by change 256 < _; omega) v
  change evalBlock histHead m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame f,by rw [e]; dsimp [t]; check_head⟩

theorem sum_head {w : Window} {m : Memory} (h C : ℕ) (high : 256 < h) (room : h+C ≤ w.hi)
    (zero : m 12 = 0) (hist : m 110 = h) (cap : m 42 = C) (starts : m 60 = (h+C : ℕ)) :
    let u := evalBlock sumHead m
    Steps w (block sumHead) m u 4 ∧ SameOutside regs m u ∧
      u 111 = C ∧ u 112 = h ∧ u 113 = (h+C : ℕ) ∧ u 114 = 0 := by
  let t : List Instruction := [.add 111 42 12 C 0,.add 112 110 12 h 0,.add 113 60 12 (h+C) 0,.lit 114 0]
  have v : Words.valid w regs t m := by dsimp [t]; check_head
  obtain ⟨safe,f,e⟩ := Words.trace (by change 256 < _; omega) v
  change evalBlock sumHead m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame f,by rw [e]; dsimp [t]; check_head⟩

theorem scatter_head {w : Window} {m : Memory} (M p stride : ℕ) (high : 256 < p)
    (room : p+stride*M ≤ w.hi) (bound : M ≤ w.hi) (fit : stride ≤ w.hi)
    (zero : m 12 = 0) (count : m 58 = M) (ptr : m 57 = p) (width : m 41 = stride) :
    let u := evalBlock scatterHead m
    Steps w (block scatterHead) m u 3 ∧ SameOutside regs m u ∧
      u 111 = M ∧ u 113 = (p+stride*M : ℕ) := by
  let t : List Instruction := [.add 111 58 12 M 0,.mul 113 58 41 M stride,.add 113 113 57 (M*stride) p]
  have equal : stride*M = M*stride := Nat.mul_comm .. 
  have v : Words.valid w regs t m := by dsimp [t]; check_head
  obtain ⟨safe,f,e⟩ := Words.trace (by change 256 < _; omega) v
  change evalBlock scatterHead m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame f,by rw [e]; dsimp [t]; check_head⟩

end LinftySVP.Layered.Main.Impl.Merge.Bucket
