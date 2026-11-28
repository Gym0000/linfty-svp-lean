import LinftySVP.Layered.Impl.ReduceBasis.MVHeightSetup
import LinftySVP.Layered.Impl.ReduceBasis.MVRankCopiesDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit ArrayKernel C5
open private save_next from LinftySVP.Layered.Impl.ReduceBasis.MVMatrixCopy

private theorem copy_row_count {m d p s cp} (B : Mat m d) (i : Fin m) (v : Memory)
    (mat : BasisAt B p s v) (hi : 257<cp) (sep : ∀ i : Fin m, ∀ j : Fin d, p+i.val*s+2*j.val+1<cp)
    (row : v 100=(i.val : ℤ)) (ptr : v 89=(rowAddr cp d i.val : ℤ)) (lit : Literals v) :
    let cell := seqs [basisCell 94 100 92,block (qwrite 89 94 ++ [.add 89 89 two])]
    Executed.count (times 92 93 rank cell) v ≤ 5+(5+11)*d := by
  intro cell
  let start := rowAddr cp d i.val
  let D := rowRegs∪words start (2*d)
  let W := wordTemps∪words start (2*d)
  let I (j : ℕ) (a : Memory) := SameOutside D v a ∧ a 89=((start+2*j : ℕ) : ℤ)
  have base : cp ≤ start := Nat.le_add_right ..
  have reg (r : R) (free : r.val∉rowRegs) : r.val∉D := by have := r.isLt; simp [D,free,words]; omega
  have free (r : R) (hr : r.val∉wordTemps) : r.val∉W := by have := r.isLt; simp [W,hr,words]; omega
  have sub : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have stable (j : ℕ) {a b : Memory} (f : SameOutside (cursors 92 93) a b) (h : I j a) : I j b :=
    ⟨h.1.trans (f.mono (Finset.subset_union_left.trans Finset.subset_union_left)),(f _ (by decide)).trans h.2⟩
  apply Executed.times_const (P := I) (D := W) 11 (by decide) (by decide) (by decide) (by decide)
    (free 92 (by decide)) (free 93 (by decide)) (free 45 (by decide)) stable _ v
    ⟨SameOutside.refl _ _,by simpa [start] using ptr⟩ mat.columns lit.1 lit.2.1
  intro j a h ix _ _
  have ma := keep_basis_below mat sep hi h.1 (by decide) (by decide) (fun k h => base.trans (Finset.mem_Ico.mp h).1)
  have la : Literals a := ⟨(h.1 _ (reg 44 (by decide))).trans lit.1,(h.1 _ (reg 45 (by decide))).trans lit.2.1,
    (h.1 _ (reg 46 (by decide))).trans lit.2.2⟩
  obtain ⟨b,read,ab,q⟩ := basisCell_path 94 100 92 a p s i.val j.val (B i j) (by decide) (by decide) (by decide)
    mat.above ma.first ma.pitch ((h.1 _ (reg 100 (by decide))).trans row) ix la.2.1 (ma.cell i j)
  let k := start+2*j.val
  obtain ⟨write,bc,next,_⟩ := save_next b k (B i j) (by dsimp [k]; omega) ((ab 89 (by decide)).trans h.2) q
    (local_literals (ab.mono (by decide : pairWrites 94⊆locals 96)) la)
  let small := wordTemps∪({k,k+1} : Finset ℕ)
  have ac : SameOutside small a _ := (ab.mono (Finset.subset_union_left.trans Finset.subset_union_left)).trans
    (bc.mono (by intro l hl; simp only [Finset.mem_insert,Finset.mem_singleton] at hl; rcases hl with rfl|rfl|rfl|rfl <;>
      first | exact Finset.mem_union_left _ (by decide) | exact Finset.mem_union_right _ (by simp)))
  have inc : small⊆W := Finset.union_subset_union (by rfl) (by intro l hl; simp [k] at hl; simp [words]; have := j.isLt; omega)
  have path : Physical cell a _ := read.seq (write.seq (Physical.skip _))
  refine ⟨_,path,ac.mono inc,⟨h.1.trans (ac.mono (inc.trans sub)),?_⟩,?_⟩
  · simpa [k,Nat.mul_succ,Nat.add_assoc] using next
  · exact Executed.straight_bound path (by rfl)

/-- The strided source matrix is copied by the actual nested pair loops.
The bound includes setup and both closing guards even at dimension zero. -/
theorem copy_matrix_count {m d p s cp} (B : Mat m d) (v : Memory) (mat : BasisAt B p s v)
    (hi : 257<cp) (sep : ∀ i : Fin m, ∀ j : Fin d, p+i.val*s+2*j.val+1<cp)
    (ptr : v 89=(cp : ℤ)) (lit : Literals v) :
    Executed.count copyBasis v ≤ 5+(5+(5+(5+11)*d))*m := by
  let D := copyRegs ∪ words cp (2*(m*d))
  let W := rowRegs ∪ words cp (2*(m*d))
  let I (j : ℕ) (a : Memory) := SameOutside D v a ∧ a 89=(rowAddr cp d j : ℤ)
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 100 101) a b) (h : I k a) : I k b :=
    ⟨h.1.trans (fr.mono (Finset.subset_union_left.trans Finset.subset_union_left)),(fr _ (by decide)).trans h.2⟩
  have free (r : R) (no : r.val∉rowRegs) : r.val∉W := by have := r.isLt; simp [W,words,no]; omega
  apply Executed.times_const (P := I) (D := W) (5+(5+11)*d) (by decide) (by decide) (by decide) (by decide)
    (free 100 (by decide)) (free 101 (by decide)) (free 45 (by decide)) stable _ v
    ⟨SameOutside.refl _ _,by simpa [rowAddr] using ptr⟩ mat.height lit.1 lit.2.1
  intro i a h ix _ _
  have ma := keep_basis_below mat sep hi h.1 (by decide) (by decide) (fun _ hw => (Finset.mem_Ico.mp hw).1)
  have reg (r : R) (no : r.val∉copyRegs) := h.1 r.val (by have := r.isLt; simp [D,words,no]; omega)
  have la : Literals a := ⟨(reg 44 (by decide)).trans lit.1,(reg 45 (by decide)).trans lit.2.1,(reg 46 (by decide)).trans lit.2.2⟩
  obtain ⟨b,path,ab,next,_⟩ := copy_row B p s cp i a ma hi sep ix h.2 la
  have bound := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at bound
  have size : words (rowAddr cp d i.val) (2*d) ⊆ words cp (2*(m*d)) := by
    intro j hj; simp [words,rowAddr] at hj ⊢; omega
  have f := ab.mono (Finset.union_subset_union (by rfl) size)
  refine ⟨b,path,f,⟨h.1.trans (f.mono (Finset.union_subset_union Finset.subset_union_right (by rfl))),?_⟩,
    copy_row_count B i a ma hi sep ix h.2 la⟩
  rw [next]; simp [rowAddr]; ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
