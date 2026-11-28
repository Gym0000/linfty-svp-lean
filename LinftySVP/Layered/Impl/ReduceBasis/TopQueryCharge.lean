import LinftySVP.Layered.Impl.ReduceBasis.TopSelection
import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryPaid
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallMeterDebit
import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameCopyPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Meter)

/-- All non-copy register setup for directQuery, through the oracle ABI. -/
def querySetup := seqs [
  SlideWorkspace.get queryRecord 141,SlideWorkspace.get coeff 4,SlideWorkspace.get SlideCalls.cursor 5,
  SlideWorkspace.get SlideCalls.rows 6,SlideWorkspace.get suffixRank 7,
  block [.const 150 0,.add 3 141 150,.add 160 6 150,.add 161 7 150,.add 162 7 7,
    .add 164 5 150,.const 165 0,.const 166 0,.const 167 0,.mul 168 6 162,.add 168 5 168]]

/-- The extra is the whole query wrapper, the parent matrix copy, the
26 setup instructions and return, and the taken threshold test (5+1). -/
def directExtra {m d} (B : Mat m d) (z : Coeff d) :=
  SlideQuery.overhead B z + SlideFrameCopy.copyFee (2*(m*d)) + 27 + 6

/-- The additional copy/control costs fit the same debit as install's
actual completion, compact transfer, and width meters. LLL and tidy keep
their complete child charges. All terms are nonnegative even at rank zero. -/
theorem pooledQueryInstall {m d} (a : SlidePort.Args m d) (fp : ℕ) :
    SlideInstall.denseFee a.coeff+SlideInstall.meterFee a fp+directExtra a.basis a.coeff+145+6 ≤
      SlideInstall.debit a.basis a.coeff := by
  let W := SlideInstall.measureArg a
  let blockWidth := width a.basis
  let coeffWidth := zwidth a.coeff
  have bw : blockWidth ≤ W := by dsimp [W,blockWidth,SlideInstall.measureArg]; omega
  have zw : coeffWidth ≤ W := by dsimp [W,coeffWidth,SlideInstall.measureArg]; omega
  have mW : m ≤ W := (show m ≤ blockWidth by dsimp [blockWidth,C5.width]; omega).trans bw
  have dW : d ≤ W := (show d ≤ blockWidth by dsimp [blockWidth,C5.width]; omega).trans bw
  have cells := Nat.mul_le_mul mW dW
  have matrixBound := SlideMemory.meter_polynomial (Meter.matrix 0 1 2 0 a.basis)
  have coeffBound := SlideMemory.meter_polynomial (Meter.vector 0 1 0 a.coeff)
  change (3+(9+(1+(SlideMemory.matrixFee m d blockWidth+(3+0)))))+10 ≤ 100*(blockWidth+2)^3 at matrixBound
  change (3+(3+(3+(SlideMemory.vectorFee d coeffWidth+(3+0)))))+10 ≤ 100*(coeffWidth+2)^3 at coeffBound
  have mb := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_right bw 2) 3)
  have zb := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_right zw 2) 3)
  have spare := SlideInstall.prefix_meter_reserve a fp
  change _+300*(W+2)^3 ≤ _ at spare
  have rest : 240+11*d+20*(m*d) ≤ 100*(W+2)^3 := by
    nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)]
  unfold directExtra SlideQuery.overhead SlideMemory.queryMeterFee SlideMeasure.cost SlideFrameCopy.copyFee
  change _+((9+(5+(5+6)*d)+(SlideMemory.matrixFee m d blockWidth+
    (SlideMemory.vectorFee d coeffWidth+(1+11))+20))+(25+10*(2*(m*d)))+27+6)+145+6 ≤ _
  omega

theorem pooledBalance {m d} (a : SlidePort.Args m d) (fp : ℕ) :
    let booked := SlideInstall.denseFee a.coeff+SlideInstall.meterFee a fp+directExtra a.basis a.coeff+145+6
    let residual := SlideInstall.debit a.basis a.coeff-booked
    booked+residual+(C5.lll (SlideInstall.tailBasis a)).work+
      (C5.tidy a.basis (SlideInstall.finalChange a)).work=(C5.install a.basis a.coeff).work := by
  intro booked residual
  rw [show booked+residual=SlideInstall.debit a.basis a.coeff from Nat.add_sub_of_le (pooledQueryInstall a fp)]
  exact (SlideInstall.work_split a.basis a.coeff).symm

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
