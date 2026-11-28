import LinftySVP.Layered.Impl.Leaf.ReplaceRow

/-! Execute one complete cofactor and normalize the corresponding rational
inverse entry. The caller retains the original determinant in register 159. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.InverseEntry

open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
open Prime.Prepare.Bird (Layout Data MatrixData Values magnitude workSet outerRegs rowRegs innerRegs passMax offset_lt)

private def prepare : Ops := [.add 75 66 5,.add 76 63 5,.add 77 159 5]
def code : Text := .seq ReplaceRow.code (.seq SignedDet.code (.seq (block prepare) Inverse.entryCode))

def writes {w n} (l : Layout w n) (row : Fin n) :=
  ReplaceRow.writes (l.a+row.val*n) (l.f+row.val*n) n ∪ SignedDet.writes l ∪ {75,76,77} ∪ Inverse.writes

def flat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Array ℤ :=
  Array.ofFn (fun i : Fin (n*n) => A i.divNat i.modNat)

theorem flat_size {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : (flat A).size = n*n := by
  simp [flat]

theorem flat_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix.ofArray (flat A) (flat_size A) = A :=
  Matrix.ofArray_ofFn _

private theorem read_matrix {n : ℕ} {R : Array ℤ} (len : R.size = n*n)
    (i j : Fin n) :
    BirdDet.get n R i.val j.val = Matrix.ofArray R len i j := by
  have inR : i.val*n+j.val < R.size := by rw [len]; exact offset_lt i.isLt j.isLt
  simp [BirdDet.get_eq,Matrix.ofArray,Array.getD,Nat.mul_comm n i.val,inR]

private theorem replacement {n : ℕ} (A : RationalBasis n) (i j r c : Fin n) :
    ReplaceRow.replace (BirdDet.get n (InverseCopy.table A)) i.val j.val r.val c.val =
      BirdDet.get n (flat (Inverse.replaced A i j)) r.val c.val := by
  rw [read_matrix (flat_size _),flat_matrix,Inverse.replaced]
  by_cases h : r = j
  · subst r
    rw [Matrix.updateRow_self]
    simp [ReplaceRow.replace,Pi.single_apply,Fin.val_inj,eq_comm]
  · have ne : r.val ≠ j.val := fun eq => h (Fin.ext eq)
    rw [ReplaceRow.replace,ite_eq_right ne,Matrix.updateRow_ne h,read_matrix (InverseCopy.table_length A),
      InverseCopy.matrix]

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

private theorem operands {w : Window} {m : Memory} {D c d : ℤ}
    (z : m 5 = 0) (rd : m 66 = D) (cof : m 63 = c) (det : m 159 = d)
    (wD : bits D ≤ (w.env 0).width) (wc : bits c ≤ (w.env 0).width) (wd : bits d ≤ (w.env 0).width)
    (room : 256 < w.hi) :
    let u := evalBlock prepare m
    Steps w (block prepare) m u 3 ∧ SameOutside {75,76,77} m u ∧
      u 75 = D ∧ u 76 = c ∧ u 77 = d := by
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have ok : safeBlock w prepare m := by
    simp [prepare,safeBlock,safeOp,Named.Op.lower,bankAddr,Op.instruction,Op.eval,
      memoryAddresses,Layered.operands,Finsupp.update_apply,z,rd,cof,det,wD,wc,wd,w0]
    omega
  have fr : writesIn ({75,76,77} : Finset ℕ) prepare m := by
    simp [prepare,writesIn,Op.writeAddress,Named.Op.lower,bankAddr]
  refine ⟨Steps.block _ ok,evalBlock_frame fr,?_⟩
  simp [prepare,evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,z,rd,cof,det]

/-- Install the signed row-replacement determinant and normalize that
physical result with the saved denominator and original signed determinant. -/
theorem path {w : Window} {n B U : ℕ} (l : Layout w n) (A : RationalBasis n)
    (i j : Fin n) (m : Memory)
    (data : Data l (BirdDet.get n (InverseCopy.table A)) (BirdDet.get n (InverseCopy.table A)) m)
    (ordered : l.a+n*n ≤ l.f) (row : m 168 = j.val) (col : m 169 = i.val) (two : m 4 = 2)
    (den : m 66 = denominator A) (det : m 159 = (integers A).det)
    (unit : 1 ≤ U) (mag : magnitude n (BirdDet.get n (flat (Inverse.replaced A i j))) U)
    (wide : bits (SignedDet.envelope n U : ℤ) ≤ (w.env 0).width)
    (Dword : bits (denominator A : ℤ) ≤ B) (cword : bits (Inverse.replaced A i j).det ≤ B)
    (dword : bits (integers A).det ≤ B) (fit : 2*B+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ 66+8*n+(n-1)*(passMax n+3)+30*(2*B+1) ∧
      SameOutside (writes l j) m u ∧ Rational.Pair u 10 (rationalInverse A i j) ∧
      Rational.Width (rationalInverse A i j) (2*B+1) := by
  let M := flat (Inverse.replaced A i j)
  let a := l.a+j.val*n
  let f := l.f+j.val*n
  have lo := l.lowA
  have lf := l.lowF
  have room : 256 < w.hi := by have := l.capA; omega
  have npos : 0 < n := by have := i.isLt; omega
  obtain ⟨v,modify,vf,source⟩ := ReplaceRow.path l data ordered i j row col
  have pr : MatrixData n l.a (BirdDet.get n M) v := by
    intro r hr c hc
    exact (source.input r hr c hc).trans (replacement A i j ⟨r,hr⟩ ⟨c,hc⟩)
  have wr : MatrixData n l.f (BirdDet.get n M) v := by
    intro r hr c hc
    exact (source.previous r hr c hc).trans (replacement A i j ⟨r,hr⟩ ⟨c,hc⟩)
  have next : Data l (BirdDet.get n M) (BirdDet.get n M) v :=
    ⟨source.a,source.f,source.g,source.dim,source.one,source.zero,pr,wr⟩
  have keep1 (r : ℕ) (low : r < 258) (out : r ∉ ReplaceRow.scratch) : v r = m r := by
    apply vf
    simp [ReplaceRow.writes,ReplaceRow.rows,cellRange,out]
    omega
  obtain ⟨s,k,cof,kb,sf,value⟩ := SignedDet.path l v (flat_size _) npos unit mag wide next
    ((keep1 4 (by decide) (by decide)).trans two)
  have keep2 (r : ℕ) (h : r < 258) (out : r ∉ outerRegs) (rs : r ≠ 63 ∧ r ≠ 64) :
      s r = v r := by
    apply sf
    have low := l.lowG
    simp [SignedDet.writes,workSet,cellRange,out,rs.1,rs.2]
    omega
  rw [flat_matrix] at value
  obtain ⟨mid,mf,hD,hC,hd⟩ := operands ((keep2 5 (by decide) (by decide) (by decide)).trans source.zero)
    ((keep2 66 (by decide) (by decide) (by decide)).trans ((keep1 66 (by decide) (by decide)).trans den))
    value ((keep2 159 (by decide) (by decide) (by decide)).trans
      ((keep1 159 (by decide) (by decide)).trans det))
    (Dword.trans (by omega)) (cword.trans (by omega)) (dword.trans (by omega)) room
  obtain ⟨u,r,normalize,rb,uf,out,ow⟩ := Inverse.entry_path A i j hD hC hd Dword cword dword room fit
  refine ⟨u,13+8*n+(k+(3+r)),modify.seq (cof.seq (mid.seq normalize)),by omega,?_,out,ow⟩
  exact ((vf.union_trans sf).union_trans mf).union_trans uf

end LinftySVP.Layered.Main.Impl.Leaf.InverseEntry
