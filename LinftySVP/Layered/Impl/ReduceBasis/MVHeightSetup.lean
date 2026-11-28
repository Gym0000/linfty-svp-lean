import LinftySVP.Layered.Impl.ReduceBasis.MVMatrixCopy
import LinftySVP.Layered.Impl.ReduceBasis.MVGramCall

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

theorem copy_matrix_path {m d} (B : Mat m d) (p s cp : ℕ) (v : Memory) (mat : BasisAt B p s v)
    (high : 257<cp) (sep : ∀ i : Fin m, ∀ j : Fin d, p+i.val*s+2*j.val+1<cp)
    (ptr : v 89=(cp : ℤ)) (lit : Literals v) :
    ∃ u, Physical copyBasis v u ∧ SameOutside (copyRegs∪words cp (2*(m*d))) v u ∧
      ∀ i j, Rational.Pair u (cp+2*(i.val*d+j.val)) (B i j) := by
  let D := copyRegs ∪ words cp (2*(m*d))
  let W := rowRegs ∪ words cp (2*(m*d))
  let I (r : ℕ) (a : Memory) := SameOutside D v a ∧ a 89=(rowAddr cp d r : ℤ) ∧
    ∀ i : Fin m, ∀ j : Fin d, i.val<r → Rational.Pair a (denseAddr cp d i.val j.val) (B i j)
  have ctr : cursors 100 101⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 100 101) a b) (h : I k a) : I k b :=
    ⟨h.1.trans (fr.mono ctr),(fr _ (by decide)).trans h.2.1,fun i j hi => keepPair fr
      (by simp [cursors,denseAddr,rowAddr,show ctl=256 from rfl]; omega)
      (by simp [cursors,denseAddr,rowAddr,show ctl=256 from rfl]; omega) (h.2.2 i j hi)⟩
  let oneRow := times 92 93 rank (seqs [basisCell 94 100 92,block (qwrite 89 94 ++ [.add 89 89 two])])
  have step (i : Fin m) (a : Memory) (h : I i.val a) (ix : a 100=(i.val : ℤ))
      (_ : a 101=((m-i.val : ℕ) : ℤ)) (_ : a 45=1) : ∃ b, Physical oneRow a b ∧ SameOutside W a b ∧ I (i.val+1) b := by
    have raw := keep_basis_below mat sep high h.1 (by decide) (by decide) (fun _ hw => (Finset.mem_Ico.mp hw).1)
    have reg (r : R) (no : r.val∉copyRegs) := h.1 r.val (by have := r.isLt; simp [D,words,no]; omega)
    have l : Literals a := ⟨(reg 44 (by decide)).trans lit.1,(reg 45 (by decide)).trans lit.2.1,(reg 46 (by decide)).trans lit.2.2⟩
    obtain ⟨b,row,ab,next,out⟩ := copy_row B p s cp i a raw high sep ix h.2.1 l
    have upper := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at upper
    have size : words (rowAddr cp d i.val) (2*d)⊆words cp (2*(m*d)) := by
      intro j hj; simp [words,rowAddr] at hj ⊢; omega
    have f := ab.mono (Finset.union_subset_union (by rfl) size)
    refine ⟨_,row,f,h.1.trans (f.mono (Finset.union_subset_union Finset.subset_union_right (by rfl))),?_,?_⟩
    · rw [next]; simp [rowAddr]; ring
    · intro l j hl
      by_cases eq : l=i
      · subst l; exact out j
      · have ne : l.val≠i.val := fun e => eq (Fin.ext e)
        have small := Nat.mul_le_mul_right d (by omega : l.val+1 ≤ i.val)
        rw [Nat.succ_mul] at small
        have no (k : ℕ) (hk : k≤1) : denseAddr cp d l.val j.val+k∉rowRegs∪words (rowAddr cp d i.val) (2*d) := by
          have nb : denseAddr cp d l.val j.val+k∉rowRegs := fun hit => by
            have bank := (show rowRegs⊆Face.bankArea by decide) hit; simp [Face.bankArea,denseAddr,rowAddr] at bank; omega
          apply Finset.notMem_union.mpr; refine ⟨nb,?_⟩
          simp [words,denseAddr,rowAddr]; have := j.isLt; omega
        exact keepPair ab (by simpa using no 0 (by decide)) (no 1 (by decide)) (h.2.2 l j (by omega))
  have init : I 0 v := ⟨SameOutside.refl _ _,by simpa [rowAddr] using ptr,by simp⟩
  have free (r : R) (no : r.val∉rowRegs) : r.val∉W := by have := r.isLt; simp [W,words,no]; omega
  obtain ⟨u,run,_,post⟩ := times_path 100 101 rows oneRow m I W (by decide) (by decide) (by decide) (by decide)
    (free 100 (by decide)) (free 101 (by decide)) (free 45 (by decide)) stable step v init mat.height lit.1 lit.2.1
  refine ⟨u,run,post.1,fun i j => ?_⟩
  simpa [denseAddr,rowAddr,Nat.mul_add,Nat.add_assoc] using post.2.2 i j i.isLt

def headerWrites : Finset ℕ := {162,163,164,165,166,167,168,169,170,49}

theorem headers_path (p m d : ℕ) (a : Memory) (ptr : a arena.val=(p : ℤ)) (row : a rows.val=(m : ℤ))
    (col : a rank.val=(d : ℤ)) (lit : Literals a) :
    ∃ b, Physical headers a b ∧ SameOutside headerWrites a b ∧ Gram.Static p m d (parked b) := by
  let os : Ops := [mov basis arena,.add stride rank rank,.const 163 0,.mul aux rows stride,
    .add 165 basis aux,.add 166 165 aux,.add 167 166 stride,.add aux rows rows,.add 168 167 aux,.add 169 168 two,.const 170 2]
  obtain ⟨path, fr⟩ := Physical.blockFrame os a headerWrites
  change a 168=(p : ℤ) at ptr
  change a 160=(m : ℤ) at row
  change a 161=(d : ℤ) at col
  refine ⟨_,path,fr,?_⟩
  constructor <;> simp [parked,Port.reg,os,mov,basis,arena,stride,rank,rows,aux,zero,two,
    evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,row,col,lit.1,lit.2.2,
    Gram.baseG,Gram.baseS,Gram.baseV,Gram.baseQ,Gram.baseT] <;> ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
