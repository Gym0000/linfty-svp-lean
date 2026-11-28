import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFeeV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitTailGeometryV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)

def visitAnswerPtr {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let cur := visitWork p B j
  if d-j<4 then cur+5 else SlidePort.outputBase (cur+7) m (d-j)

/-- Committed coefficient and all its cells lie below the next install frame. -/
theorem visitAnswerRoom {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :
    visitWork p B j ≤ visitAnswerPtr p B j ∧ visitAnswerPtr p B j+(d-j)≤visitNode p B (j+1) := by
  let cur := visitWork p B j
  let D := visitDual B j
  let r := d-j
  change cur ≤ (if r<4 then cur+5 else SlidePort.outputBase (cur+7) m r) ∧
    (if r<4 then cur+5 else SlidePort.outputBase (cur+7) m r)+r ≤
    (if r<4 then askWork cur m r else SlidePort.scratchBase (cur+7) (Mapped.shortArgs D) .shortVia)
  have e : r=d-j := rfl
  by_cases small : r<4
  · simp only [small,ite_true,askWork]; omega
  · have no : ¬d-j<4 := small
    simp only [small,no,ite_false,SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,
      SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,e]; omega

def visitInstallLayout {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d) :
    SlidePlacedInstall.Layout m (d-j) := by
  let a := visitPlanesAt p B j
  let c := visitNode p B (j+1)
  let n := visitNode p B j
  have first := (visitLayouts_ok B (p+2*m*d) j hj.le).cursor
  change p+2*m*d+96+2*(d*d)≤n at first
  have planes : TailPlaneOrder a n m d (d-j) c := visitTailPlaneOrder p B j
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,endAt⟩ := planes
  have ans := visitAnswerRoom p B j
  change a.stop≤visitAnswerPtr p B j ∧ visitAnswerPtr p B j+(d-j)≤c at ans
  exact {
    fp := c,bp := a.dual,zp := visitAnswerPtr p B j,dst := a.install,high := by omega,
    basisHigh := by omega,coeffHigh := by omega,outHigh := by omega,basisEnd := by omega,
    coeffEnd := ans.2, outEnd := by omega}

theorem visitPlacedInstallFee {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) :
    let D := visitDual B j
    let a : SlidePort.Args m (d-j) := {basis := D,coeff := (childRun D).out}
    let l := visitInstallLayout p B hp hj
    79+SlidePlacedInstall.fee l a+63 ≤ visitInstallAllowance B j := by
  intro D a l
  have dom := visit_admissible B ad hj
  change SlideOracleV2.Admissible a.basis at dom
  let T := SlideInstall.tailBasis a
  let F := SlideInstall.finalChange a
  have entry := SlidePlacedInstall.fundedStart a l.fp
  have inside := SlidePlacedInstall.innerBalance a l dom
  have embedded := SlidePlacedInstall.actualEmbed l a
  have hp' : 257<l.work := by
    have h := l.high
    dsimp [SlidePlacedInstall.Layout.work,SlidePlacedInstall.Layout.base,SlideInstall.bufferStart]; omega
  have tree := SlideLLL.settled hp' T (SlideLLL.installNumerical hp' a dom)
  have work := SlideInstall.work_split a.basis a.coeff
  change (visitInstalled B j).work=SlideInstall.debit a.basis a.coeff+(lll T).work+(C5.tidy a.basis F).work at work
  change SlideBudget.actual (SlidePlacedInstall.blockPath l a)+SlidePlacedInstall.embeddedPrice a+
    SlideBudget.actual (SlidePlacedInstall.tidyPath l a) ≤
    (SlideInstall.debit a.basis a.coeff-SlidePlacedInstall.startUsed a l.fp)+(C5.tidy a.basis F).work at inside
  change 79+(SlideInstall.denseFee a.coeff+SlideInstall.meterFee a l.fp+
    (applyFee m (d-j) (width a.basis+width (intMatrixRat (C5.completion a.coeff)))+
    SlideBudget.actual (SlidePlacedInstall.blockPath l a)+SlideBudget.actual (SlidePlacedInstall.embedPath l a)+
    SlideBudget.actual (SlidePlacedInstall.tidyPath l a))+SlideLLL.arraySteps hp' T+SlideLLL.wrapperFee m ((d-j)-1))+63 ≤
    (visitInstalled B j).work-visitInstallCredit B j
  have used : SlidePlacedInstall.startUsed a l.fp=visitInstallCredit B j+168+
      (SlideInstall.denseFee a.coeff+SlideInstall.meterFee a l.fp)+SlideLLL.wrapperFee m ((d-j)-1)+
      applyFee m (d-j) (width a.basis+width (intMatrixRat (C5.completion a.coeff))) := rfl
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
