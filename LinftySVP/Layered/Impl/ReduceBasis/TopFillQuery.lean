import LinftySVP.Layered.Impl.ReduceBasis.TopFillQueryCopy
import LinftySVP.Layered.Impl.ReduceBasis.TopFillQueryMeter
import LinftySVP.Layered.Impl.ReduceBasis.TopFillQueryRecord
import LinftySVP.Layered.Impl.ReduceBasis.TopFillPeak
import LinftySVP.Layered.Impl.ReduceBasis.TopC5Remaining
import LinftySVP.Layered.Proofs.C5.WorkBits
import LinftySVP.Layered.Proofs.C5.WidthsExplicitWords

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Known reg)

theorem fillQueryWrapperP (w : Window) {m d} (B : Mat m d) (z : Coeff d) (rp dst p src ops pk : ℕ)
    (r : SlideQuery.Room rp dst p d) (last : p+2*(m*d) ≤ w.hi) (pb : p<w.hi) (mb : m<w.hi) (db : d<w.hi)
    (above : src=0 ∨ p+2*m*d ≤ src) (srcEnd : src=0 ∨ src+d ≤ w.hi)
    (wb : (width B).size ≤ (w.env 0).width) (wz : (zwidth z).size ≤ (w.env 0).width)
    (ws : (width B+zwidth z).size ≤ (w.env 0).width)
    (wf : (arithmeticFee (width B+zwidth z)).size ≤ (w.env 0).width)
    (wo : ops.size ≤ (w.env 0).width) (wp : pk.size ≤ (w.env 0).width)
    (words : ∀ i j, bits (B i j).num ≤ (w.env 0).width ∧ bits ((B i j).den : ℤ) ≤ (w.env 0).width)
    (vector : ∀ i, bits (z i) ≤ (w.env 0).width) :
    PFrag w (.seq SlideQuery.copyCode (.seq SlideQuery.chargeCode SlideQuery.recordCode))
      (wrapperCells rp dst d) (SlideQuery.Borrowed B z rp dst p src ops pk)
      (Known [SlideMemory.coeff dst z]) (SlideQuery.overhead B z) := by
  have rh := r.above; have gap := r.desc; have ez := r.output
  intro u h
  obtain ⟨v,k,st,bk,fr,ready⟩ := fillQueryCopyP w B z rp dst p src ops pk r mb db pb above srcEnd vector u h
  obtain ⟨c,l,sm,bl,fm,par,work,bill⟩ := fillQueryMeterP w B z rp dst p ops pk r last mb db
    wb wz ws wf wp words vector v ready
  obtain ⟨out,j,sr,bj,ff,_⟩ := fillQueryRecordP w rp dst p m d ops (arithmeticFee (width B+zwidth z))
    rh (by omega) (by omega) pb mb db wo wf c ⟨par,work,bill.1⟩
  have tail := (fm.mono Finset.subset_union_left).trans (ff.mono Finset.subset_union_right)
  have zval : ∀ i, out (dst+i.val)=z i := by
    rcases ready.answer with ⟨null,_⟩|⟨_,vec⟩
    · omega
    · intro i
      apply (tail _ ?_).trans (vec i)
      simp [SlideQuery.chargeCells,widthWrites,billWrites,locals,SlideQuery.recordCells,show ctl=256 from rfl]
      omega
  refine ⟨out,k+(l+j),st.seq (sm.seq sr),by unfold SlideQuery.overhead; omega,?_,zval,trivial⟩
  exact ((fr.mono (Finset.subset_union_left.trans Finset.subset_union_left)).trans
    (fm.mono (Finset.subset_union_right.trans Finset.subset_union_left))).trans (ff.mono Finset.subset_union_right)

theorem fillRoundsWorkMono {n} (A : RationalBasis n) (i j : ℕ) (le : i ≤ j) (last : j ≤ n) :
    (rounds A i).work ≤ (rounds A j).work := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    · have old := ih (by omega) (by omega)
      have next := (rounds_next A ⟨j,by omega⟩).2
      have nextLe : (rounds A j).work ≤ (rounds A (j+1)).work := by
        simpa only [next] using (Nat.le_add_right (rounds A j).work (oneRound (rounds A j).out ⟨j,by omega⟩).work)
      exact old.trans nextLe

theorem fillQueryWorkLe {n} (A : RationalBasis n) (j : Fin n) (small : n-j.val<64) :
    (query (@exactMV) (roundBlock A j)).work ≤ (runReduction A).work := by
  have rd := round_work (rounds A j.val).out j
  have next := (rounds_next A j).2
  have mono := fillRoundsWorkMono A (j.val+1) n (by omega) le_rfl
  have last := final_work A
  have eq : selectCoeff (roundBlock A j)=query (@exactMV) (roundBlock A j) := ite_eq_left small
  dsimp only at rd
  rw [eq] at rd
  omega

/-- The fixed small-query wrapper, with exactly the frozen C5Remaining type. -/
theorem queryWrapper_proved : QueryWrapper := by
  intro a w A reach sz j small _ src source
  let B := roundBlock A j
  let q := exactMV B
  let fee := arithmeticFee (width B+zwidth q.out)
  have qw : (query (@exactMV) B).work.size ≤ (w.env 0).width :=
    stdBelow sz ((Nat.size_le_size (fillQueryWorkLe A j small)).trans (reachable_work_bits reach))
  have fees : (query (@exactMV) B).work=fee+q.work := by simp [query,Run.work,q,fee]
  have low : width B+zwidth q.out ≤ fee := FillPeak.arithmeticGood _ ()
  have bW : (width B).size ≤ (w.env 0).width :=
    (Nat.size_le_size (show width B ≤ (query (@exactMV) B).work by omega)).trans qw
  have zW : (zwidth q.out).size ≤ (w.env 0).width :=
    (Nat.size_le_size (show zwidth q.out ≤ (query (@exactMV) B).work by omega)).trans qw
  have sW : (width B+zwidth q.out).size ≤ (w.env 0).width :=
    (Nat.size_le_size (show width B+zwidth q.out ≤ (query (@exactMV) B).work by omega)).trans qw
  have fW : fee.size ≤ (w.env 0).width := (Nat.size_le_size (show fee ≤ (query (@exactMV) B).work by omega)).trans qw
  have oW : q.work.size ≤ (w.env 0).width :=
    (Nat.size_le_size (show q.work ≤ (query (@exactMV) B).work by omega)).trans qw
  have bp : ∀ i k, bits (B i k).num ≤ (w.env 0).width ∧ bits ((B i k).den : ℤ) ≤ (w.env 0).width := by
    intro i k
    have wd := Widths.entry_of_width B (Widths.projected_width_std reach j) i k
    exact ⟨stdBelow sz wd.num,stdBelow sz wd.den⟩
  have zp : ∀ i, bits (q.out i) ≤ (w.env 0).width := fun i =>
    stdBelow sz ((Widths.coeff_word _ i).trans (Widths.exact_coeff_width_std reach j small))
  obtain ⟨fpEq,workEq,num,space⟩ := rootRoom sz
  have high := w.above
  have product : a.n*(a.n-j.val) ≤ a.n*a.n := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have place := queryRoom (fp := frameBase w a.n) (n := a.n) (r := a.n-j.val) (by omega) (Nat.sub_le ..)
  exact fillQueryWrapperP w B q.out _ _ _ src q.work q.peak place (by omega)
    (by omega) (by omega) (by omega) (source.imp_right And.left) (source.imp_right And.right)
    bW zW sW fW oW ((Nat.size_le_size (FillPeak.exactGood B)).trans oW) bp zp

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
