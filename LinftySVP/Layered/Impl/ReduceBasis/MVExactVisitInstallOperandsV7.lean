import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitCommittedInputV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitActualKernelsV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths Preprocessing FasterSVP.GDD26 SlideSteps SlideMemory
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords
open private C5.completion_unit_all C5.combine_unit C5.embed_unit from LinftySVP.Layered.Proofs.C5.Slide

def visitInstallArgs {m d} (B : Mat m d) (j : ℕ) : SlidePort.Args m (d-j) :=
  {basis := visitDual B j,coeff := (childRun (visitDual B j)).out}

def visitInnerOperands {m r} (a : SlidePort.Args m r) :=
  let H := SlideInstall.shifted a
  let N := SlideInstall.tailBasis a
  let V := (lll N).out
  let E := embed (d := r) 1 V
  let U := SlideInstall.finalChange a
  SlideInstall.measureArg a + width (intMatrixRat V) + width (intMatrixRat E) +
    width (intMatrixRat U) + ShortPage.gramData H + SlideTidy.costArg a.basis U

/-- All operand and ledger argument widths used by the child install come
from the actual selected coefficient and the two computed integer changes. -/
theorem visitInnerReserveWords {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    let a := visitInstallArgs B j
    let r := d-j
    (m+d+2)*(4*visitInnerOperands a+4)+Kern4.passWords m r (SlideTidy.costArg a.basis (SlideInstall.finalChange a)) ≤
      reserveWords m d (width B) := by
  intro a r
  let x := m+d+2
  let D := a.basis
  let z := a.coeff
  let C := C5.completion z
  let H := SlideInstall.shifted a
  let N := SlideInstall.tailBasis a
  let V := (lll N).out
  let E := embed (d := r) 1 V
  let U := SlideInstall.finalChange a
  let F := applyChange D U
  have hx : 2≤x := by dsimp only [x]; omega
  have hm : m≤x := by dsimp only [x]; omega
  have hr : r≤x := by dsimp only [x]; omega
  have dom : SlideOracleV2.Admissible D := visit_admissible B ad hj
  have eq : LLL.updated F U=(C5.install D z).out := by
    have model := congrArg Run.out (SlideInstall.install_model a)
    rw [SlideTidy.model] at model
    exact model.symm
  apply linearize (x := x) (k := 303) hx
  intro e wb
  have lift {n k} (small : n+2 ≤ x^k*(width B+2)) : n ≤ x^(e+3+k) := by
    apply (Nat.le_add_right _ 2).trans (small.trans _)
    rw [pow_add]; exact (Nat.mul_le_mul_left _ ((Nat.add_le_add_right wb 2).trans (by c5_matrix_bound hx))).trans_eq (Nat.mul_comm ..)
  have wD : width D≤x^(e+19) := lift (k := 16) (n := width D) (reserve_dual_width B ad j)
  have wN : width N≤x^(e+125) := lift (k := 122) (n := width N) ((max_le_iff.mp (Kern4.reserveVisitEncoding B ad hj)).1)
  obtain ⟨zW,iW⟩ := reserve_child_powers hx D dom hm hr wD
  change zwidth z≤x^(e+67) at zW
  change width (intMatrixRat (C5.install D z).out)≤x^(e+83) at iW
  have cW : width (intMatrixRat C)≤x^(e+83) := completion_power hx z dom.positive hr zW
  have wH : width H≤x^(e+107) := by
    change width (D*intMatrixRat C) ≤ x^(e+83+24)
    simpa only [Nat.max_eq_right (show e+19≤e+83 by omega)] using product_power hx D (intMatrixRat C) hm hr hr wD cW
  have wV : width (intMatrixRat V)≤x^(e+183) := (lll_output_power hx N ((visit_lll_ranks B ad hj).1) hm ((Nat.sub_le r 1).trans hr) wN).2
  have wE : width (intMatrixRat E)≤x^(e+201) := embed_power hx 1 V hr wV
  have wU : width (intMatrixRat U)≤x^(e+225) := by
    have factor : intMatrixRat U=intMatrixRat C*intMatrixRat E := by
      change intMatrixRat (combine C E)=_; simp only [combine,intMatrixRat,Matrix.map_mul]
    rw [factor]
    simpa only [Nat.max_eq_right (show e+83≤e+201 by omega)] using product_power hx _ _ hr hr hr cW wE
  have wF : width F≤x^(e+249) := by
    change width (D*intMatrixRat U) ≤ x^(e+225+24)
    simpa only [Nat.max_eq_right (show e+19≤e+225 by omega)] using product_power hx D (intMatrixRat U) hm hr hr wD wU
  have wCost : SlideTidy.costArg D U≤x^(e+255) := by
    change width D+width F+width (intMatrixRat U)+width (intMatrixRat (LLL.updated F U))≤_
    rw [eq]; exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add wD wF) wU) iW).trans (by c5_matrix_bound hx)
  have wGram := ShortPage.gram_data_power hx H hm hr wH
  have payload : visitInnerOperands a≤x^(e+263) := by
    change (width D+zwidth z+width H+width N+width (intMatrixRat C))+width (intMatrixRat V)+width (intMatrixRat E)+
      width (intMatrixRat U)+ShortPage.gramData H+SlideTidy.costArg D U≤_
    calc
      _ ≤ (x^(e+19)+x^(e+67)+x^(e+107)+x^(e+125)+x^(e+83))+x^(e+183)+x^(e+201)+x^(e+225)+x^(e+107+40)+x^(e+255) := by gcongr
      _ ≤ _ := by c5_matrix_bound hx
  have dim : m+r+2≤x := by dsimp only [x]; omega
  have coef : 20485≤x^15 := (show 20485≤2^15 by decide).trans (Nat.pow_le_pow_left hx 15)
  change x*(4*visitInnerOperands a+4)+20485*(m+r+2)^3*(SlideTidy.costArg D U+2) ≤ x^(e+303)
  calc
    _ ≤ x*(4*x^(e+263)+4)+x^15*x^3*(x^(e+255)+2) := by gcongr
    _ ≤ _ := by c5_matrix_bound hx

/-- The numerical ends of the install are checked at its actual allocated
working pointer, including the empty trailing basis when the visit rank is one. -/
theorem visitInstallInnerKernels {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let a := visitInstallArgs B j
    let l := visitInstallLayout p B hp hj
    let U := SlideInstall.finalChange a
    Kern3.BankArrayRule w l.work (SlideInstall.tailBasis a) ∧
      Top.PRule w (ConditionBank.code SlideTidy.code) (LLL.owned l.work m (d-j) \ RegisterBounds.holes)
        (copiedOperands a.basis U l.work)
        [reg 216 (C5.tidy a.basis U).localOps,reg 217 (C5.tidy a.basis U).peak,
          change (LLL.uBase l.work m (d-j)) (C5.tidy a.basis U).out] (SlideTidy.tidyFee a.basis U) := by
  intro a l U
  refine ⟨(Kern4.reserveVisitLLL w p B ad hp fit hj).1,?_⟩
  have dom : SlideOracleV2.Admissible a.basis := visit_admissible B ad hj
  have unit : IsUnit U.det := C5.combine_unit (C5.completion_unit_all a.coeff)
    (C5.embed_unit 1 (by omega) _ (C5.lll_unit _))
  have rank := FasterSVP.GDD26.fullColRank_mul_intMatrix a.basis dom.independent U unit
  have words := visitInnerReserveWords B ad hj
  have fw := fit.2
  change reserveWords m d (width B)+_+2 ≤ _ at fw
  have bound : Kern4.passWords m (d-j) (SlideTidy.costArg a.basis U) ≤ (w.env 0).width :=
    (Nat.le_add_left ..).trans (words.trans (by omega))
  have high := l.high
  have start : l.fp+96 ≤ l.work := by dsimp [SlidePlacedInstall.Layout.work,SlidePlacedInstall.Layout.base,SlideInstall.bufferStart]; omega
  have cap := visitKernelRoom p B hp ad hj (Or.inr (rfl : l.fp=visitNode p B (j+1)))
    (Nat.le_add_right m d) ((Nat.sub_le d j).trans (Nat.le_add_left d m)) (Nat.zero_le _)
  have lim : LLL.limit l.work m (d-j) ≤ w.hi := (le_max_left ..).trans (cap.2.2.le.trans fit.1)
  have mh : m ≤ w.hi := (visitTailRoom p B hp ad hj w fit).2.2.2.1.le
  exact raw_tidy_public w a.basis U l.work (by omega) dom unit
    (Kern4.tidySafe₂ w a.basis U l.work (by omega) dom.positive lim mh (Kern4.tidyWidths₂_linear _ _ rank bound))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
