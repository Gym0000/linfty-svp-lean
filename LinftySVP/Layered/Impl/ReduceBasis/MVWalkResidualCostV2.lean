import LinftySVP.Layered.Impl.ReduceBasis.MVResidual
import LinftySVP.Layered.Impl.ReduceBasis.MVScoreCostV2

/-! The residual `t+Bz` that opens every walk iteration, at its actual count:
per row one position row, one target read, one normalized addition and one
two-word store. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26

def residualTime (m d W : ℕ) := 5+(5+(rowTime d W+6+(74+60*residualWidth d W)+5))*m

theorem residual_count {m d B t z tr zr p s tp zp v} {dst : ℕ}
    (h : @MetricInput m d B t z tr zr p s tp zp v) (out : R) (atOut : v out.val=(dst : ℤ))
    (outH : 106≤out.val) (th : 106≤tr.val) (zh : 106≤zr.val) (bounds : Below B p s tp zp dst)
    (limit : ℕ) (wb : width B≤limit) (wz : zwidth z≤limit) (wt : ∀ i, Rational.Width (t i) limit) :
    Executed.count (residualTo out tr zr) v ≤ residualTime m d limit := by
  let K := residualWidth d limit
  let per := rowTime d limit+6+(74+60*K)+5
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
      (_ : a 101=((m-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical row a b ∧ SameOutside W a b ∧ Inv (i.val+1) b ∧ Executed.count row a ≤ per := by
    have mat := h.below bounds th zh q.1
    obtain ⟨b,c,pos,read,ab,bc,value,pt⟩ := metric_inputs mat (by omega) (by omega) i ix
    have ac : SameOutside rowTemps a c := (ab.mono (by decide)).trans (bc.mono (by decide))
    have tmp : rowTemps⊆residualRegs := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
    have lit := local_literals (ac.mono tmp) mat.literals
    obtain ⟨e,plus,ce,sum⟩ := qbin_path .add 104 102 90 c (t i) (position B z i) lit pt value
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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
    have rowBill := row_count B z i p s zp 100 zr (by decide) (by omega) a mat.matrix mat.vector
      mat.vectorPtr ix mat.literals limit wb wz
    have readBill := Executed.straight_bound read (k := 6) (by rfl)
    have rowW := position_width B z i wb wz
    have tt : limit≤K := by dsimp [K,residualWidth]; omega
    have rr : rowWidth d limit≤K := by dsimp [K,residualWidth]; omega
    have addBill := qbin_count .add 104 102 90 c _ _ K (width_mono (wt i) tt) (width_mono rowW rr)
      lit pt value (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have saveBill := Executed.straight_bound save (k := 5) (by rfl)
    have stop := save.seq (Physical.skip _)
    have ps := plus.seq stop
    have rp := read.seq ps
    have bound : Executed.count row a ≤ per := by
      change Executed.count (.seq _ (.seq _ (.seq _ (.seq _ .skip)))) a ≤ _
      unfold rowValue
      rw [Executed.seq pos rp,Executed.seq read ps,Executed.seq plus stop,Executed.seq save (Physical.skip _),Executed.skip]
      dsimp only [per]; omega
    refine ⟨u,pos.seq rp,toW,⟨total,?_⟩,bound⟩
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
  have upper := Executed.times_const (i := 100) (k := 101) (len := rows) (t := row) per
    (by decide) (by decide) (by decide) (by decide) (free 100 (by simp)) (free 101 (by simp)) (free 45 (by simp))
    stable step v init h.matrix.height h.literals.1 h.literals.2.1
  change Executed.count (times 100 101 rows row) v ≤ _
  unfold residualTime
  exact upper

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
