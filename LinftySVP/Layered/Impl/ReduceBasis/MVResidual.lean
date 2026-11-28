import LinftySVP.Layered.Impl.ReduceBasis.MVMetricRows
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorUpdate

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

def residualRegs := locals 106
def rowTemps := (residualRegs.erase 100).erase 101

theorem setQ_path (dst i src : R) (p j : ℕ) (x : ℚ) (m : Memory) (hi : 257<p) (dh : 49<dst.val)
    (sh : 49 < src.val) (ss : (src+1).val=src.val+1) (dp : m dst.val=(p : ℤ))
    (ix : m i.val=(j : ℤ)) (q : Rational.Pair m src.val x) (oneV : m 45=1) :
    let k := p+2*j
    ∃ u, Physical (setQ dst i src) m u ∧ SameOutside {48,49,k,k+1} m u ∧ Rational.Pair u k x := by
  intro k
  let os : Ops := [.add aux i i,.add aux dst aux] ++ qwrite aux src
  have same : ((p : ℤ)+(j+j))=(k : ℤ) := by dsimp [k]; push_cast; ring
  have extra : ((k : ℤ)+1).toNat=k+1 := by omega
  have f := evalBlock_frame (ops := os) (m := m) (d := ({48,49,k,k+1} : Finset ℕ)) (by
    simp (disch := omega) [os,qwrite,aux,addr,one,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,
      ix,dp,same,oneV,extra,ite_eq_right])
  refine ⟨_,Physical.blockRun os m (by simp [os,qwrite,Named.Op.lower]),f,?_⟩
  constructor <;>
    simp (disch := omega) [os,qwrite,aux,addr,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      ix,dp,same,oneV,extra,ss,q.num,q.den,ite_eq_right] <;> omega

structure Below {m d} (B : Mat m d) (p s tp zp dst : ℕ) : Prop where
  high : 257<dst
  basis : ∀ i : Fin m, ∀ j : Fin d, p+i.val*s+2*j.val+1<dst
  target : tp+2*m≤dst
  z : zp+d≤dst

theorem MetricInput.below {m d B t z tr zr p s tp zp dst k v a}
    (h : @MetricInput m d B t z tr zr p s tp zp v) (bounds : Below B p s tp zp dst)
    (th : 106≤tr.val) (zh : 106≤zr.val) (fr : SameOutside (residualRegs ∪ words dst k) v a) :
    MetricInput B t z tr zr p s tp zp a := by
  have hd := bounds.high
  have mem (j : ℕ) (hi : 257<j) (lo : j<dst) := fr j (by
    simp [residualRegs,outside_data (n := 106) (by decide) hi,words]; omega)
  have pair {i : ℕ} {q : ℚ} (hi : 257 < i) (lo : i+1<dst) (rp : Rational.Pair v i q) : Rational.Pair a i q :=
    ⟨(mem _ hi (by omega)).trans rp.num,(mem _ (by omega) lo).trans rp.den⟩
  have reg (r : R) (hh : 106≤r.val) := fr r.val (by
    have := r.isLt; simp [residualRegs,outside_reg r hh,words]; omega)
  have bh := h.matrix.above
  have matrix : BasisAt B p s a := ⟨(reg rows (by decide)).trans h.matrix.height,
    (reg rank (by decide)).trans h.matrix.columns,(reg basis (by decide)).trans h.matrix.first,
    (reg stride (by decide)).trans h.matrix.pitch,bh,fun i j => pair (by omega) (bounds.basis i j) (h.matrix.cell i j)⟩
  refine ⟨matrix,?_,?_,(reg tr th).trans h.pointPtr,(reg zr zh).trans h.vectorPtr,?_⟩
  · rcases h.point with v|⟨high,v⟩
    · exact Or.inl v
    · exact Or.inr ⟨high,fun i => pair (by omega) (by have := bounds.target; have := i.isLt; omega) (v i)⟩
  · rcases h.vector with v|⟨high,v⟩
    · exact Or.inl v
    · exact Or.inr ⟨high,fun i => (mem _ (by omega) (by have := bounds.z; have := i.isLt; omega)).trans (v i)⟩
  · refine ⟨(fr _ ?_).trans h.literals.1,(fr _ ?_).trans h.literals.2.1,(fr _ ?_).trans h.literals.2.2⟩ <;>
      simp [residualRegs,locals,words,show ctl=256 from rfl] <;> omega

theorem residual_path {m d B t z tr zr p s tp zp v} {dst : ℕ}
    (h : @MetricInput m d B t z tr zr p s tp zp v) (out : R) (atOut : v out.val=(dst : ℤ))
    (outH : 106≤out.val) (th : 106≤tr.val) (zh : 106≤zr.val) (bounds : Below B p s tp zp dst) :
    ∃ u, Physical (residualTo out tr zr) v u ∧ SameOutside (residualRegs ∪ words dst (2*m)) v u ∧
      PointAt u dst (t+position B z) := by
  let W := rowTemps ∪ words dst (2*m)
  let Inv (k : ℕ) (a : Memory) := SameOutside (residualRegs ∪ words dst (2*k)) v a ∧
    ∀ i : Fin m, i.val<k → Rational.Pair a (dst+2*i.val) ((t+position B z) i)
  have hd := bounds.high
  have ctr : cursors 100 101⊆residualRegs := by decide
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 100 101) a b) (q : Inv k a) : Inv k b :=
    ⟨q.1.trans (fr.mono (ctr.trans Finset.subset_union_left)),fun i hi =>
      keepPair fr (by simp [cursors,show ctl=256 from rfl]; omega) (by simp [cursors,show ctl=256 from rfl]; omega) (q.2 i hi)⟩
  let row := seqs [positionRow 100 zr,getQ 102 tr 100,qbin .add 104 102 rowValue,setQ out 100 104]
  have step (i : Fin m) (a : Memory) (q : Inv i.val a) (ix : a 100=(i.val : ℤ))
      (_ : a 101=((m-i.val : ℕ) : ℤ)) (_ : a 45=1) : ∃ b, Physical row a b ∧ SameOutside W a b ∧ Inv (i.val+1) b := by
    have mat := h.below bounds th zh q.1
    obtain ⟨b,c,pos,read,ab,bc,value,pt⟩ := metric_inputs mat (by omega) (by omega) i ix
    have ac : SameOutside rowTemps a c := (ab.mono (by decide)).trans (bc.mono (by decide))
    have tmp : rowTemps⊆residualRegs := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
    have lit := local_literals (ac.mono tmp) mat.literals
    obtain ⟨e,plus,ce,sum⟩ := qbinAt .add 104 102 90 lit pt value
    have ae := ac.trans (ce.mono (by decide))
    have outReg : a out.val=v out.val := q.1 _ (by have := out.isLt; simp [residualRegs,outside_reg out outH,words]; omega)
    have destP := (ae _ (fun hit => outside_reg out outH (tmp hit))).trans (outReg.trans atOut)
    obtain ⟨u,save,eu,val⟩ := setQ_path out 100 104 dst i.val _ e hd (by omega) (by decide) (by decide)
      destP ((ae 100 (by decide)).trans ix) sum (local_literals (ae.mono tmp) mat.literals).2.1
    let k := dst+2*i.val
    have small : SameOutside (rowTemps ∪ ({k,k+1} : Finset ℕ)) a u :=
      (ae.mono Finset.subset_union_left).trans (eu.mono (by
        intro j hj; simp [k] at hj ⊢; rcases hj with rfl|rfl|h|h <;> simp_all [rowTemps,residualRegs,locals]))
    have sub {n : ℕ} (lt : i.val<n) : rowTemps ∪ ({k,k+1} : Finset ℕ) ⊆ rowTemps ∪ words dst (2*n) := by
      intro j hj; rcases Finset.mem_union.mp hj with f|f
      · exact Finset.mem_union_left _ f
      · apply Finset.mem_union_right; simp [k] at f; simp [words]; omega
    have toW := small.mono (sub i.isLt)
    have grow : words dst (2*i.val)⊆words dst (2*(i.val+1)) := by intro j hj; simp [words] at hj ⊢; omega
    have total := (q.1.mono (Finset.union_subset_union (by rfl) grow)).trans
      (small.mono ((sub (Nat.lt_succ_self _)).trans (Finset.union_subset_union tmp (by rfl))))
    refine ⟨u,pos.seq (read.seq (plus.seq (save.seq (Physical.skip _)))),toW,total,?_⟩
    intro j hj
    by_cases eq : j=i
    · subst j; exact val
    · have ne : j.val≠i.val := fun same => eq (Fin.ext same)
      have no (n : ℕ) (hn : n≤1) : dst+2*j.val+n∉rowTemps ∪ ({k,k+1} : Finset ℕ) := by
        have low : dst+2*j.val+n∉rowTemps := fun hit => outside_data (n := 106) (by decide) (by omega) (tmp hit)
        simp [k,low]; omega
      exact keepPair small (by simpa using no 0 (by decide)) (no 1 (by decide)) (q.2 j (by omega))
  have init : Inv 0 v := ⟨SameOutside.refl _ _,by simp⟩
  have free (i : ℕ) (hi : i=100 ∨ i=101 ∨ i=45) : i∉W := by
    rcases hi with rfl|rfl|rfl <;> simp [W,rowTemps,residualRegs,locals,words,show ctl=256 from rfl] <;> omega
  obtain ⟨u,run,_,post⟩ := times_path 100 101 rows row m Inv W (by decide) (by decide) (by decide) (by decide)
    (free 100 (by simp)) (free 101 (by simp)) (free 45 (by simp)) stable step v init h.matrix.height h.literals.1 h.literals.2.1
  exact ⟨u,run,post.1,Or.inr ⟨hd,fun i => post.2 i i.isLt⟩⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
