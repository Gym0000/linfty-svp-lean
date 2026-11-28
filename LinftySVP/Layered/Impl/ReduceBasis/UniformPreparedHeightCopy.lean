import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedIterations
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedWordBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightCopyDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV MV.Height
open private Height.save_next from LinftySVP.Layered.Impl.ReduceBasis.MVMatrixCopy
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem writeNextSafe {w : Window} {T X k : ℕ} (x : ℚ) (hi : 257<k) (endAt : k+2≤T)
    (addrW : T.size ≤ X) (width : Rational.Width x X) (room : T ≤ w.hi) (wide : X ≤ (w.env 0).width)
    (v : Memory) (ptr : v 89=(k : ℤ)) (data : Rational.Pair v 94 x) (lit : Literals v) :
    safeBlock w (qwrite 89 94 ++ [.add 89 89 two]) v := by
  have rd (n : ℕ) (hn : n ≤ T) : bits (n : ℤ) ≤ (w.env 0).width := (Nat.size_le_size hn).trans (addrW.trans wide)
  have numW := width.num.trans wide
  have denW : addressBits x.den ≤ (w.env 0).width := width.den.trans wide
  have pW : addressBits k ≤ (w.env 0).width := rd k (by omega)
  have plusW : bits ((k : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add,Nat.cast_one] using rd (k+1) (by omega)
  simp (disch := omega) [qwrite,addr,one,two,safeBlock,safeOp,Op.instruction,Op.eval,Named.Op.lower,bank,
    memoryAddresses,operands,Finsupp.update_apply,ptr,lit.2.1,lit.2.2,(by omega),data.num,(data.den),pW,plusW,numW,denW,
    show (44:ℕ)≠k by omega,show (44:ℕ)≠k+1 by omega,show (45:ℕ)≠k by omega,show (45:ℕ)≠k+1 by omega,show (46:ℕ)≠k by omega,show (46:ℕ)≠k+1 by omega,show (48:ℕ)≠k by omega,show (48:ℕ)≠k+1 by omega,show (89:ℕ)≠k by omega,show (89:ℕ)≠k+1 by omega,show (94:ℕ)≠k by omega,show (94:ℕ)≠k+1 by omega,show (95:ℕ)≠k by omega,show (95:ℕ)≠k+1 by omega,
    show bits (1:ℤ) ≤ _ from (rd 1 (by omega)),show bits (2:ℤ) ≤ _ from (rd 2 (by omega))] <;> omega

private def heightCell := seqs [basisCell 94 100 92,block (qwrite 89 94 ++ [.add 89 89 two])]

private theorem rowRun {m d p s cp T X} (B : Mat m d) (i : Fin m) (v : Memory)
    (mat : BasisAt B p s v) (hi : 257<cp) (sep : ∀ i : Fin m, ∀ j : Fin d, p+i.val*s+2*j.val+1<cp)
    (row : v 100=(i.val : ℤ)) (ptr : v 89=(rowAddr cp d i.val : ℤ)) (lit : Literals v)
    (room : cp+2*(m*d) ≤ T) (aW : T.size ≤ X) (mW : m.size ≤ X) (dW : d.size ≤ X)
    (sW : s.size ≤ X) (bw : ∀ i j, Rational.Width (B i j) X) (w : Window) (top : T ≤ w.hi)
    (wide : X ≤ (w.env 0).width) :
    ∃ b k, Steps w (MV.times 92 93 rank heightCell) v b k ∧ k ≤ SlideMeasure.cost d 11 := by
  let start := rowAddr cp d i.val
  let D := rowRegs ∪ words start (2*d)
  let W := wordTemps ∪ words start (2*d)
  let Inv (j : ℕ) (a : Memory) := SameOutside D v a ∧ a 89=((start+2*j : ℕ) : ℤ)
  have base : cp ≤ start := Nat.le_add_right ..
  have reg (r : R) (free : r.val∉rowRegs) : r.val∉D := by have := r.isLt; simp [D,free,words]; omega
  have free (r : R) (hr : r.val∉wordTemps) : r.val∉W := by have := r.isLt; simp [W,hr,words]; omega
  have sub : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have stable (j : ℕ) {a b : Memory} (f : SameOutside (cursors 92 93) a b) (h : Inv j a) : Inv j b :=
    ⟨h.1.trans (f.mono (Finset.subset_union_left.trans Finset.subset_union_left)),(f _ (by decide)).trans h.2⟩
  have loop := FragmentIn.times 92 93 rank heightCell d 11 T X Inv W (by decide) (by decide) (by decide)
    (by decide) (free 92 (by decide)) (free 93 (by decide)) (free 45 (by decide)) stable (by omega)
    (max_le ((Nat.size_le_size (by omega : 1 ≤ T)).trans aW) dW) (by
      intro j win fit a pre
      obtain ⟨h,ix,_,_⟩ := pre
      have ma := keep_basis_below mat sep hi h.1 (by decide) (by decide) (fun k h => base.trans (Finset.mem_Ico.mp h).1)
      have la : Literals a := ⟨(h.1 _ (reg 44 (by decide))).trans lit.1,(h.1 _ (reg 45 (by decide))).trans lit.2.1,
        (h.1 _ (reg 46 (by decide))).trans lit.2.2⟩
      have sEnd := sep i j
      obtain ⟨b,l,read,fee,ab,q⟩ := basisCellIn 94 100 92 p s i.val j.val T X (B i j) (by decide)
        (by decide) (by decide) mat.above (by omega) aW ((Nat.size_le_size i.isLt.le).trans mW) sW
        (bw i j) win fit a ⟨ma.first,ma.pitch,(h.1 _ (reg 100 (by decide))).trans row,ix,la.2.1,ma.cell i j⟩
      let k := start+2*j.val
      have hk : 257<k := by dsimp [k]; omega
      have capRow := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at capRow
      have kend : k+2 ≤ T := by dsimp [k,start,rowAddr]; have := j.isLt; omega
      have next := (ab 89 (by decide)).trans h.2
      have lb := local_literals (ab.mono (by decide : pairWrites 94⊆locals 96)) la
      let os : Ops := qwrite 89 94 ++ [.add 89 89 two]
      have written := Steps.block os (writeNextSafe _ hk kend aW (bw i j) fit.1 fit.2 b next q lb)
      obtain ⟨_,bc,past,_⟩ := Height.save_next b k (B i j) hk next q lb
      let small := wordTemps∪({k,k+1} : Finset ℕ)
      have ac : SameOutside small a (evalBlock os b) := (ab.mono (Finset.subset_union_left.trans Finset.subset_union_left)).trans
        (bc.mono (by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl|rfl|rfl|rfl <;>
          first | exact Finset.mem_union_left _ (by decide) | exact Finset.mem_union_right _ (by simp)))
      have inc : small⊆W := Finset.union_subset_union (by rfl) (by
        intro z hz; simp [k] at hz; simp [words]; have := j.isLt; omega)
      refine ⟨_,_,read.seq (written.seq (Steps.skip _ _)),?_,ac.mono inc,h.1.trans (ac.mono (inc.trans sub)),?_⟩
      · change l+4+0≤11
        change l≤7 at fee
        omega
      · simpa [k,Nat.mul_succ,Nat.add_assoc] using past)
  obtain ⟨b,k,path,fee,_⟩ := loop w ⟨top,wide⟩ v
    ⟨⟨SameOutside.refl _ _,by simpa [start] using ptr⟩,mat.columns,lit.1,lit.2.1⟩
  exact ⟨b,k,path,fee⟩

/-- Dense copy of a strided matrix. The heap bound includes exactly its
destination pairs and all source pairs lie strictly below it. -/
theorem heightCopyIn {m d p s cp T X} (B : Mat m d) (hi : 257<cp)
    (sep : ∀ i : Fin m, ∀ j : Fin d, p+i.val*s+2*j.val+1<cp) (endAt : cp+2*(m*d)≤T)
    (aW : T.size≤X) (mW : m.size≤X) (dW : d.size≤X) (sW : s.size≤X) (bw : ∀ i j, Rational.Width (B i j) X) :
    FragmentIn copyBasis (copyRegs ∪ words cp (2*(m*d))) (fun v => BasisAt B p s v ∧ v 89=(cp:ℤ) ∧ Literals v)
      (fun v => ∀ i j, Rational.Pair v (cp+2*(i.val*d+j.val)) (B i j))
      ⟨SlideMeasure.cost m (SlideMeasure.cost d 11),T,X⟩ := by
  apply runWithSpec (fun v h => copy_matrix_path B p s cp v h.1 hi sep h.2.1 h.2.2)
  rintro w fit v ⟨mat,ptr,lit⟩
  let D := copyRegs ∪ words cp (2*(m*d))
  let W := rowRegs ∪ words cp (2*(m*d))
  let Inv (j : ℕ) (a : Memory) := SameOutside D v a ∧ a 89=(rowAddr cp d j : ℤ)
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 100 101) a b) (h : Inv k a) : Inv k b :=
    ⟨h.1.trans (fr.mono (Finset.subset_union_left.trans Finset.subset_union_left)),(fr _ (by decide)).trans h.2⟩
  have free (r : R) (no : r.val∉rowRegs) : r.val∉W := by have := r.isLt; simp [W,words,no]; omega
  have loop := FragmentIn.times 100 101 rows _ m (SlideMeasure.cost d 11) T X Inv W (by decide) (by decide)
    (by decide) (by decide) (free 100 (by decide)) (free 101 (by decide)) (free 45 (by decide)) stable
    (by omega) (max_le ((Nat.size_le_size (by omega : 1 ≤ T)).trans aW) mW) (by
      intro i win cap a pre
      obtain ⟨h,ix,_,_⟩ := pre
      have ma := keep_basis_below mat sep hi h.1 (by decide) (by decide) (fun _ hw => (Finset.mem_Ico.mp hw).1)
      have reg (r : R) (no : r.val∉copyRegs) : r.val∉D := by have := r.isLt; simp [D,words,no]; omega
      have la : Literals a := ⟨(h.1 _ (reg 44 (by decide))).trans lit.1,(h.1 _ (reg 45 (by decide))).trans lit.2.1,
        (h.1 _ (reg 46 (by decide))).trans lit.2.2⟩
      obtain ⟨b,k,path,fee⟩ := rowRun B i a ma hi sep ix h.2 la endAt aW mW dW sW bw win cap.1 cap.2
      obtain ⟨b',ref,ab,next,_⟩ := copy_row B p s cp i a ma hi sep ix h.2 la
      obtain rfl : b = b' := ref.memory path
      have bound := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at bound
      have size : words (rowAddr cp d i.val) (2*d) ⊆ words cp (2*(m*d)) := by
        intro j hj; simp [words,rowAddr] at hj ⊢; omega
      have fr := ab.mono (Finset.union_subset_union (by rfl) size)
      refine ⟨_,_,path,fee,fr,⟨h.1.trans (fr.mono (Finset.union_subset_union Finset.subset_union_right (by rfl))),?_⟩⟩
      rw [next]; simp [rowAddr]; ring)
  obtain ⟨b,k,path,fee,_⟩ := loop w fit v ⟨⟨SameOutside.refl _ _,by simpa [rowAddr] using ptr⟩,mat.height,lit.1,lit.2.1⟩
  exact ⟨_,_,path,fee⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
