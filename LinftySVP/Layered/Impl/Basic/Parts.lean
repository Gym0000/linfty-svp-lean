import LinftySVP.Layered.Impl.Basic.Run
import LinftySVP.Layered.Impl.Merge.Words

/-! Caller-owned loop parts with their raw paths: advancing to the next scale
and publishing the incumbent. Addresses are recomputed from register zero and
the caller's own packet header, so no register has to survive a child. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)
open Merge

/-! ### Stored words -/

theorem stored_nil (m : Memory) (p : ℕ) : Stored m p [] := fun i hi => by simp at hi

theorem stored_cons {m : Memory} {p : ℕ} {x : ℤ} {xs : List ℤ} :
    Stored m p (x :: xs) ↔ m p = x ∧ Stored m (p+1) xs := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.succ_pos _),fun i hi => ?_⟩
    have step : m (p+(i+1)) = xs[i] := h (i+1) (Nat.succ_lt_succ hi)
    rwa [show p+1+i = p+(i+1) by omega]
  · rintro ⟨h0,h⟩ i hi
    cases i with
    | zero => exact h0
    | succ i =>
      have step := h i (Nat.lt_of_succ_lt_succ hi)
      rwa [show p+1+i = p+(i+1) by omega] at step

theorem stored_append {m : Memory} {p : ℕ} {xs ys : List ℤ} :
    Stored m p (xs ++ ys) ↔ Stored m p xs ∧ Stored m (p+xs.length) ys := by
  constructor
  · intro h
    constructor
    · intro i hi
      have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · intro i hi
      have := h (xs.length+i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨hx,hy⟩ i hi
    by_cases lt : i < xs.length
    · rw [List.getElem_append_left lt]
      exact hx i lt
    · have len : i-xs.length < ys.length := by simp at hi; omega
      rw [List.getElem_append_right (by omega)]
      have := hy (i-xs.length) len
      rwa [show p+xs.length+(i-xs.length) = p+i by omega] at this

theorem stored_keep {m u : Memory} {p : ℕ} {xs : List ℤ} (h : Stored m p xs)
    (same : ∀ i, p ≤ i → i < p+xs.length → u i = m i) : Stored u p xs :=
  fun i hi => (same _ (by omega) (by omega)).trans (h i hi)

/-- The spill header and its two word blocks, cell by cell. -/
theorem saved_iff {a : Input} {w c : Window} {rem : ℕ} {bw log : List ℤ} {m : Memory} {sv : ℕ} :
    Stored m sv (savedWords a w c rem bw log) ↔
      m sv = c.ptr ∧ m (sv+1) = rem ∧ m (sv+2) = scalePtr a w rem ∧ m (sv+3) = log.length ∧
        m (sv+4) = 0 ∧ Stored m (sv+5) bw ∧ Stored m (sv+5+bw.length) log := by
  unfold savedWords
  rw [stored_append,stored_append]
  simp only [stored_cons,List.length_cons,List.length_nil,Nat.add_assoc,Nat.reduceAdd,
    List.length_append]
  constructor
  · rintro ⟨⟨⟨h0,h1,h2,h3,h4,_⟩,hb⟩,hl⟩
    exact ⟨h0,h1,h2,h3,h4,hb,by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hl⟩
  · rintro ⟨h0,h1,h2,h3,h4,hb,hl⟩
    exact ⟨⟨⟨h0,h1,h2,h3,h4,stored_nil _ _⟩,hb⟩,
      by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hl⟩

/-! ### Advancing to the next scale -/

/-- Decrement the remaining count, move the scale pointer by one rational
and empty the log. The loop guard is the new count. -/
def nextOps : Ops :=
  [.const 10 1,.load 11 0,.add 12 0 11,.add 12 12 10,
   .add 13 12 10,.load 14 13,.sub 14 14 10,.store 13 14,
   .add 13 13 10,.load 15 13,.const 21 2,.add 15 15 21,.store 13 15,
   .add 13 13 10,.const 22 0,.store 13 22,.add 4 14 22]

def scaleNext : Text := block nextOps

/-- The straight-line block on plain numbers: `P` is the packet pointer, `l`
its payload length, and the spill header starts at `P+l+1`. -/
private theorem next_block {w : Window} {m : Memory} {P l rem sp : ℕ} (above : 257 < P)
    (room : P+l+1+6 ≤ w.hi) (pos : 0 < rem) (remHi : rem ≤ w.hi) (spHi : sp+2 ≤ w.hi)
    (base : m 0 = P) (head : m P = l) (s1 : m (P+l+1+1) = rem) (s2 : m (P+l+1+2) = sp) :
    let u := evalBlock nextOps m
    Steps w (block nextOps) m u 17 ∧
      SameOutside ({4,10,11,12,13,14,15,21,22,P+l+1+1,P+l+1+2,P+l+1+3} : Finset ℕ) m u ∧
      u (P+l+1+1) = ((rem-1 : ℕ) : ℤ) ∧ u (P+l+1+2) = ((sp+2 : ℕ) : ℤ) ∧ u (P+l+1+3) = 0 ∧
      u 4 = ((rem-1 : ℕ) : ℤ) := by
  let tr : List Words.Instruction :=
    [.lit 10 1,.load 11 0 P l,.add 12 0 11 P l,.add 12 12 10 (P+l) 1,
     .add 13 12 10 (P+l+1) 1,.load 14 13 (P+l+1+1) rem,.sub 14 14 10 rem 1,
     .store 13 14 (P+l+1+1) (rem-1),
     .add 13 13 10 (P+l+1+1) 1,.load 15 13 (P+l+1+2) sp,.lit 21 2,.add 15 15 21 sp 2,
     .store 13 15 (P+l+1+2) (sp+2),
     .add 13 13 10 (P+l+1+2) 1,.lit 22 0,.store 13 22 (P+l+1+3) 0,.add 4 14 22 (rem-1) 0]
  have ok : Words.valid w
      ({4,10,11,12,13,14,15,21,22,P+l+1+1,P+l+1+2,P+l+1+3} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,head,s1,s2] <;>
    (repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock nextOps m = _ at e
  refine ⟨Steps.block nextOps safe,evalBlock_frame fr,?_,?_,?_,?_⟩
  all_goals
    rw [e]
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
       Finsupp.update_apply] <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip

theorem next_path {a : Input} {w c : Window} (fit : sized w a (treeDepth a.n+20) (seeded a))
    (rem : ℕ) (bw log : List ℤ) (m : Memory) (pos : 0 < rem) (le : rem ≤ (grid a).length)
    (fits : (savedWords a w c rem bw log).length+1 ≤ page a.n a.S)
    (home : Home a w c rem bw log m) :
    ∃ u j, Steps w scaleNext m u j ∧ j ≤ 17 ∧ SameOutside (footprint w) m u ∧
      Home a w c (rem-1) bw [] u ∧ u 4 = ((rem-1 : ℕ) : ℤ) := by
  have above := w.above
  have len := seeded_length a
  have room : w.ptr+(seeded a).length+1+(treeDepth a.n+20)*page a.n a.S ≤ w.hi := fit.1
  have pageLe : page a.n a.S ≤ (treeDepth a.n+20)*page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [savedWords_length] at fits
  obtain ⟨s0,s1,s2,_,s4,sb,_⟩ := saved_iff.mp home.saved
  have spv : scalePtr a w rem = w.ptr+2*a.n*a.n+7+2*((grid a).length-rem) := rfl
  have spn : scalePtr a w (rem-1) = scalePtr a w rem+2 := by
    unfold scalePtr
    omega
  obtain ⟨steps,same,v1,v2,v3,v4⟩ := next_block (w := w) (m := m) (P := w.ptr)
    (l := (seeded a).length) (rem := rem) (sp := scalePtr a w rem) above (by omega) pos (by omega)
    (by omega) home.base (stored_cons.mp home.parent).1 s1 s2
  have keep : ∀ i, (i < 258 → i ∉ ({4,10,11,12,13,14,15,21,22} : Finset ℕ)) →
      (i < w.ptr+(seeded a).length+1+1 ∨ w.ptr+(seeded a).length+1+3 < i) →
      evalBlock nextOps m i = m i := by
    intro i reg cell
    apply same
    simp only [Finset.mem_insert,Finset.mem_singleton] at reg ⊢
    omega
  refine ⟨_,_,steps,le_rfl,same.mono ?_,?_,v4⟩
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    omega
  · refine ⟨(keep 0 (by simp) (by omega)).trans home.base,
      (keep 1 (by simp) (by omega)).trans home.brk,(keep 2 (by simp) (by omega)).trans home.top,
      stored_keep home.parent (fun i lo up => keep i (by intro; omega) (by simp at up; omega)),
      saved_iff.mpr ⟨(keep _ (by intro; omega) (by omega)).trans s0,v1,?_,v3,
        (keep _ (by intro; omega) (by omega)).trans s4,
        stored_keep sb (fun i lo up => keep i (by intro; omega) (by omega)),stored_nil _ _⟩⟩
    rw [v2,spn]

/-! ### Publishing the incumbent -/

/-- Addresses and the copy cursor: the incumbent starts five cells into the
spill page and goes to the first payload cell of the caller's packet. -/
def endHead : Ops :=
  [.const 10 1,.load 11 0,.add 12 0 11,.add 12 12 10,
   .add 13 0 10,.load 14 13,.add 14 14 14,
   .const 21 5,.add 16 12 21,.add 17 0 10,.const 22 0,.add 18 14 22]

/-- The new header and break of the caller's packet. -/
def endTail : Ops := [.store 0 14,.add 15 0 14,.add 15 15 10,.store 1 15]

def scalesEnd : Text := .seq (block endHead) (.seq Leaf.Copy.code (block endTail))

private theorem end_head {w : Window} {m : Memory} {P l n : ℕ} (above : 257 < P)
    (room : P+l+1+6 ≤ w.hi) (dim : n+n ≤ w.hi) (base : m 0 = P) (head : m P = l)
    (first : m (P+1) = n) :
    let u := evalBlock endHead m
    Steps w (block endHead) m u 12 ∧
      SameOutside ({10,11,12,13,14,16,17,18,21,22} : Finset ℕ) m u ∧
      u 16 = ((P+l+1+5 : ℕ) : ℤ) ∧ u 17 = ((P+1 : ℕ) : ℤ) ∧ u 18 = ((n+n : ℕ) : ℤ) ∧
      u 14 = ((n+n : ℕ) : ℤ) ∧ u 10 = 1 := by
  let tr : List Words.Instruction :=
    [.lit 10 1,.load 11 0 P l,.add 12 0 11 P l,.add 12 12 10 (P+l) 1,
     .add 13 0 10 P 1,.load 14 13 (P+1) n,.add 14 14 14 n n,
     .lit 21 5,.add 16 12 21 (P+l+1) 5,.add 17 0 10 P 1,.lit 22 0,.add 18 14 22 (n+n) 0]
  have ok : Words.valid w ({10,11,12,13,14,16,17,18,21,22} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,head,first] <;>
    (repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock endHead m = _ at e
  refine ⟨Steps.block endHead safe,evalBlock_frame fr,?_,?_,?_,?_,?_⟩
  all_goals
    rw [e]
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
       Finsupp.update_apply] <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip

private theorem end_tail {w : Window} {m : Memory} {P k : ℕ} (above : 257 < P)
    (room : P+k+1 ≤ w.hi) (base : m 0 = P) (brk : m 1 = 257) (count : m 14 = k)
    (one : m 10 = 1) :
    let u := evalBlock endTail m
    Steps w (block endTail) m u 4 ∧ SameOutside ({15,P,257} : Finset ℕ) m u ∧
      u P = (k : ℤ) ∧ u 257 = ((P+k+1 : ℕ) : ℤ) := by
  let tr : List Words.Instruction :=
    [.store 0 14 P k,.add 15 0 14 P k,.add 15 15 10 (P+k) 1,.store 1 15 257 (P+k+1)]
  have ok : Words.valid w ({15,P,257} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,brk,count,one] <;>
    (repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock endTail m = _ at e
  refine ⟨Steps.block endTail safe,evalBlock_frame fr,?_,?_⟩
  all_goals
    rw [e]
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
       Finsupp.update_apply] <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip

theorem seeded_first (a : Input) : ∃ rest, seeded a = (a.n : ℤ) :: rest := ⟨_,rfl⟩

theorem finish_path {a : Input} {w c : Window} (fit : sized w a (treeDepth a.n+20) (seeded a))
    (bw log : List ℤ) (m : Memory) (bwLen : bw.length = 2*a.n)
    (words : ∀ z ∈ bw, bits z ≤ (w.env 0).width)
    (fits : (savedWords a w c 0 bw log).length+1 ≤ page a.n a.S)
    (home : Home a w c 0 bw log m) :
    ∃ u j, Steps w scalesEnd m u j ∧ j ≤ 16*a.n+20 ∧ SameOutside (footprint w) m u ∧
      PacketData w bw u := by
  have above := w.above
  have len := seeded_length a
  have room : w.ptr+(seeded a).length+1+(treeDepth a.n+20)*page a.n a.S ≤ w.hi := fit.1
  have pageLe : page a.n a.S ≤ (treeDepth a.n+20)*page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [savedWords_length] at fits
  obtain ⟨_,_,_,_,_,sb,_⟩ := saved_iff.mp home.saved
  obtain ⟨head,rest⟩ := stored_cons.mp home.parent
  obtain ⟨tail,shape⟩ := seeded_first a
  rw [shape] at rest
  have first : m (w.ptr+1) = (a.n : ℤ) := (stored_cons.mp rest).1
  have twoN : a.n+a.n = bw.length := by omega
  obtain ⟨st1,same1,c16,c17,c18,c14,c10⟩ := end_head (w := w) (m := m) (P := w.ptr)
    (l := (seeded a).length) (n := a.n) above (by omega) (by omega) home.base head first
  generalize evalBlock endHead m = v at st1 same1 c16 c17 c18 c14 c10
  have keep1 : ∀ i, i ∉ ({10,11,12,13,14,16,17,18,21,22} : Finset ℕ) → v i = m i := same1
  have data : Stored v (w.ptr+(seeded a).length+1+5) bw :=
    stored_keep sb (fun i lo up => keep1 i (by simp; omega))
  rw [twoN] at c18 c14
  obtain ⟨u2,st2,same2,copied⟩ := Leaf.Copy.path (w := w) (xs := bw) (m := v)
    (src := w.ptr+(seeded a).length+1+5) (dst := w.ptr+1) (by omega) (by omega) (by omega)
    (by omega) (Or.inl (by omega)) ⟨c16,c17,c18⟩ data words
  have reg2 : ∀ r, r ∉ Leaf.Copy.bankWrites → r < w.ptr+1 → u2 r = v r := fun r hr lt =>
    same2 r (Leaf.Copy.reg_outside hr lt)
  have b0 : u2 0 = w.ptr :=
    (reg2 0 (by decide) (by omega)).trans ((keep1 0 (by decide)).trans home.base)
  have b1 : u2 1 = 257 :=
    (reg2 1 (by decide) (by omega)).trans ((keep1 1 (by decide)).trans home.brk)
  have b2 : u2 2 = w.hi :=
    (reg2 2 (by decide) (by omega)).trans ((keep1 2 (by decide)).trans home.top)
  have b10 : u2 10 = 1 := (reg2 10 (by decide) (by omega)).trans c10
  obtain ⟨st3,same3,hd,bk⟩ := end_tail (w := w) (m := u2) (P := w.ptr) (k := bw.length) above
    (by omega) b0 b1 ((reg2 14 (by decide) (by omega)).trans c14) b10
  generalize evalBlock endTail u2 = u3 at st3 same3 hd bk
  have keep3 : ∀ i, i ∉ ({15,w.ptr,257} : Finset ℕ) → u3 i = u2 i := same3
  refine ⟨u3,12+(8*bw.length+4+4),st1.seq (st2.seq st3),by omega,?_,?_⟩
  · refine (same1.mono ?_).trans ((same2.mono (Leaf.Copy.writes_subset (by omega) (by omega))).trans
      (same3.mono ?_))
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
      omega
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
      omega
  · refine ⟨(keep3 0 (by simp; omega)).trans b0,(keep3 1 (by simp; omega)).trans b1,
      (keep3 2 (by simp; omega)).trans b2,bk,by omega,hd,?_⟩
    intro i hi
    rw [keep3 _ (by simp; omega)]
    have at_i := copied i hi
    rwa [show w.ptr+1+i = w.ptr+1+i from rfl]

end LinftySVP.Layered.Main.Impl.Basic
