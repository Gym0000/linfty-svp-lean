import LinftySVP.Layered.Impl.ReduceBasis.MVLayerDoneItem
import LinftySVP.Layered.Impl.ReduceBasis.MVHeight

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit C5 ArrayKernel

def wordTemps : Finset ℕ := pairWrites 94 ∪ {48,89}
def rowRegs := cursors 92 93 ∪ wordTemps
def copyRegs := cursors 100 101 ∪ rowRegs
def rowAddr (base d i : ℕ) := base+2*(i*d)
def denseAddr (base d i j : ℕ) := rowAddr base d i+2*j

theorem keep_basis_below {m d B p s a b regs H cp} (h : @BasisAt m d B p s a)
    (sep : ∀ i : Fin m, ∀ j : Fin d, p+i.val*s+2*j.val+1<cp) (hi : 257<cp)
    (f : SameOutside (regs∪H) a b) (small : regs⊆Face.bankArea)
    (ports : ∀ i∈({160,161,162,164} : Finset ℕ),i∉regs) (above : ∀ i∈H,cp ≤ i) : BasisAt B p s b := by
  have reg (i : R) (live : i.val∈({160,161,162,164} : Finset ℕ)) := f i.val (Finset.notMem_union.mpr ⟨ports _ live,
    fun w => by have := above _ w; have := i.isLt; omega⟩)
  have safe (i : ℕ) (low : 257 < i) (cap : i<cp) : i∉regs∪H := Finset.notMem_union.mpr
    ⟨fun w => by have := small w; simp [Face.bankArea] at this; omega,fun w => by have := above _ w; omega⟩
  have hbase := h.above
  exact ⟨(reg rows (by decide)).trans h.height,(reg rank (by decide)).trans h.columns,
    (reg basis (by decide)).trans h.first,(reg stride (by decide)).trans h.pitch,hbase,
    fun i j => keepPair f (safe _ (by omega) (by have := sep i j; omega)) (safe _ (by omega) (sep i j)) (h.cell i j)⟩

private theorem save_next (v : Memory) (k : ℕ) (x : ℚ) (high : 257<k) (ptr : v 89=(k : ℤ)) (data : Rational.Pair v 94 x)
    (lit : Literals v) :
    let os := qwrite 89 94 ++ [.add 89 89 two]
    let b := evalBlock os v
    Physical (block os) v b ∧ SameOutside {48,89,k,k+1} v b ∧ b 89=((k+2 : ℕ) : ℤ) ∧ Rational.Pair b k x := by
  intro os b
  have nxt : ((k : ℤ)+1).toNat=k+1 := by omega
  refine ⟨Physical.blockRun os v (by simp [os,qwrite,Named.Op.lower]),evalBlock_frame ?_,?_,?_⟩
  · simp (disch := omega) [os,qwrite,addr,one,writesIn,Op.writeAddress,Op.eval,Named.Op.lower,bank,ptr,lit.2.1,nxt,Finsupp.update_apply,ite_eq_right]
  all_goals try constructor
  all_goals simp (disch := omega) [b,os,qwrite,addr,one,two,evalBlock,Op.eval,Named.Op.lower,bank,ptr,lit.2.1,lit.2.2,nxt,
    Finsupp.update_apply,data.num,data.den,ite_eq_right] <;> omega

theorem copy_row {m d} (B : Mat m d) (p s cp : ℕ) (i : Fin m) (v : Memory)
    (mat : BasisAt B p s v) (hi : 257<cp) (sep : ∀ i : Fin m, ∀ j : Fin d, p+i.val*s+2*j.val+1<cp)
    (row : v 100=(i.val : ℤ)) (ptr : v 89=(rowAddr cp d i.val : ℤ)) (lit : Literals v) :
    let start := rowAddr cp d i.val
    let oneCell := seqs [basisCell 94 100 92,block (qwrite 89 94 ++ [.add 89 89 two])]
    ∃ u, Physical (times 92 93 rank oneCell) v u ∧ SameOutside (rowRegs∪words start (2*d)) v u ∧
      u 89=((start+2*d : ℕ) : ℤ) ∧ ∀ j : Fin d, Rational.Pair u (start+2*j.val) (B i j) := by
  intro start oneCell
  let D := rowRegs∪words start (2*d)
  let W := wordTemps∪words start (2*d)
  let I (k : ℕ) (a : Memory) := SameOutside D v a ∧ a 89=((start+2*k : ℕ) : ℤ) ∧
    ∀ j : Fin d, j.val<k → Rational.Pair a (start+2*j.val) (B i j)
  have base : cp ≤ start := Nat.le_add_right ..
  have reg (r : R) (free : r.val∉rowRegs) : r.val∉D := by have := r.isLt; simp [D,free,words]; omega
  have ctr : cursors 92 93⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have sub : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 92 93) a b) (h : I k a) : I k b :=
    ⟨h.1.trans (fr.mono ctr),(fr _ (by decide)).trans h.2.1,fun j u => keepPair fr
      (by simp [cursors,show ctl=256 from rfl]; omega) (by simp [cursors,show ctl=256 from rfl]; omega) (h.2.2 j u)⟩
  have step (j : Fin d) (a : Memory) (h : I j.val a) (col : a 92=(j.val : ℤ))
      (_ : a 93=((d-j.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical oneCell a b ∧ SameOutside W a b ∧ I (j.val+1) b := by
    have basisA := keep_basis_below mat sep hi h.1 (by decide) (by decide)
      (fun k hk => base.trans (Finset.mem_Ico.mp hk).1)
    have la : Literals a := ⟨(h.1 _ (reg 44 (by decide))).trans lit.1,(h.1 _ (reg 45 (by decide))).trans lit.2.1,
      (h.1 _ (reg 46 (by decide))).trans lit.2.2⟩
    obtain ⟨b,load,ab,q⟩ := basisCell_path 94 100 92 a p s i.val j.val (B i j) (by decide) (by decide) (by decide)
      mat.above basisA.first basisA.pitch ((h.1 _ (reg 100 (by decide))).trans row) col la.2.1 (basisA.cell i j)
    let k := start+2*j.val
    obtain ⟨write,bc,idx,val⟩ := save_next b k (B i j) (by dsimp [k]; omega) ((ab 89 (by decide)).trans h.2.1) q
      (local_literals (ab.mono (by decide : pairWrites 94⊆locals 96)) la)
    let small := wordTemps ∪ ({k,k+1} : Finset ℕ)
    have ac : SameOutside small a _ := (ab.mono (Finset.subset_union_left.trans Finset.subset_union_left)).trans
      (bc.mono (by intro l hl; simp only [Finset.mem_insert,Finset.mem_singleton] at hl; rcases hl with rfl|rfl|rfl|rfl <;>
        first | exact Finset.mem_union_left _ (by decide) | exact Finset.mem_union_right _ (by simp)))
    have sc : small⊆W := Finset.union_subset_union (by rfl) (by intro l hl; simp [k] at hl; simp [words]; have := j.isLt; omega)
    refine ⟨_,load.seq (write.seq (Physical.skip _)),ac.mono sc,h.1.trans (ac.mono (sc.trans sub)),?_,?_⟩
    · simpa [k,Nat.mul_succ,Nat.add_assoc] using idx
    · intro l hl
      by_cases eq : l=j
      · subst l; exact val
      · have ne : l.val≠j.val := fun e => eq (Fin.ext e)
        have no (b : ℕ) (hb : b≤1) : start+2*l.val+b∉small := by
          have free : start+2*l.val+b∉wordTemps := fun hit => by
            have g := (show wordTemps⊆Face.bankArea by decide) hit; simp [Face.bankArea] at g; omega
          simp [small,k,free]; omega
        exact keepPair ac (by simpa using no 0 (by decide)) (no 1 (by decide)) (h.2.2 l (by omega))
  have init : I 0 v := ⟨SameOutside.refl _ _,by simpa using ptr,by simp⟩
  have free (r : R) (small : r.val∉wordTemps) : r.val∉W := by have := r.isLt; simp [W,words,small]; omega
  obtain ⟨b,go,_,out⟩ := times_path 92 93 rank oneCell d I W (by decide) (by decide) (by decide) (by decide)
    (free 92 (by decide)) (free 93 (by decide)) (free 45 (by decide)) stable step v init mat.columns lit.1 lit.2.1
  exact ⟨_,go,out.1,out.2.1,fun j => out.2.2 j j.isLt⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
