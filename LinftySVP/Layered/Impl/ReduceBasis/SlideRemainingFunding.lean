import LinftySVP.Layered.Impl.ReduceBasis.SlideShortProductFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideFundedTrajectory
import LinftySVP.Layered.Impl.ReduceBasis.SlideFuelMeasured
import LinftySVP.Layered.Impl.ReduceBasis.SlidePlacedInstallFees

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePrimal
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

/-- Distribute the actual nested install cost among its component subcalls.
The V2 credit is allocated even though the V1 provider can run within query.work. -/
theorem priced {m d old} (o : Oracle) (B : Mat m d) (l : Layout m d old) :
    let a := childArgs o B
    let c := l.child
    let T := SlideInstall.tailBasis a
    let R := C5.tidy B (SlideInstall.finalChange a)
    let first := SlideInstall.debit B a.coeff
    let paid := SlideOracleV2.extra B+SlideAsk.overhead B a.coeff+168+
      (SlideInstall.denseFee a.coeff+SlideInstall.meterFee a c.fp)+SlideLLL.wrapperFee m (d-1)
    SlideLLL.Numerical (p := c.work) (by have h := c.high; dsimp [SlidePlacedInstall.Layout.work,SlideInstall.bufferStart,SlidePlacedInstall.Layout.base]; omega) T →
    SlidePlacedInstall.arithmeticCost c a ≤ (first-paid)+R.work →
    fee o B l+SlideOracleV2.extra B ≤ (C5.primal o B).work := by
  intro a c T R first paid lll numerical
  have actual := (SlideBudget.paid_iff (SlidePlacedInstall.run c a (l.rp+5) (l.zp+d+2*(m*d)) (old.length+1)) _).mp
    (SlidePlacedInstall.paid c a (l.rp+5) (l.zp+d+2*(m*d)) (old.length+1))
  change installationFee o B l ≤ SlidePlacedInstall.fee c a at actual
  have core := SlideLLL.settled _ T lll
  have split := SlideLLL.primalBalance o a c.fp rfl
  change paid≤first ∧ (C5.query o B).work+paid+(first-paid)+(C5.lll T).work+R.work=(C5.primal o B).work at split
  change installationFee o B l ≤ SlideInstall.denseFee a.coeff+SlideInstall.meterFee a c.fp+
    SlidePlacedInstall.arithmeticCost c a+SlideLLL.arraySteps (p := c.work) _ T+SlideLLL.wrapperFee m (d-1) at actual
  change 26+((C5.query o B).work+SlideAsk.overhead B a.coeff)+(79+installationFee o B l+63)+SlideOracleV2.extra B ≤ _
  dsimp only [paid] at split numerical
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePrimal
