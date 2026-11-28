import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLSlideOperands
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortProductFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideInstall (fullChange changedBasis projectedBasis tailChange embedded bufferStart measureArg tailBasis finalChange)
open FasterSVP.GDD26 (intMatrixRat)

noncomputable def arithmeticCost {m d} (l : Layout m d) (a : SlidePort.Args m d) :=
  applyFee m d (width a.basis+width (intMatrixRat (C5.completion a.coeff)))+SlideBudget.actual (blockPath l a)+
    SlideBudget.actual (embedPath l a)+SlideBudget.actual (tidyPath l a)

noncomputable def fee {m d} (l : Layout m d) (a : SlidePort.Args m d) :=
  let tree := SlideLLL.arraySteps (p := l.work) (by placed_install_bounds l) (tailBasis a)
  SlideInstall.denseFee a.coeff+SlideInstall.meterFee a l.fp+arithmeticCost l a+tree+SlideLLL.wrapperFee m (d-1)

set_option maxHeartbeats 1200000 in
theorem paid {m d} (l : Layout m d) (a : SlidePort.Args m d) (rp wp cnt : ℕ) :
    PaidRule SlideProgram.install (area l) (inputs l a rp wp cnt) (exit l a rp wp cnt) (fee l a) := by
  let W := width a.basis+width (intMatrixRat (C5.completion a.coeff))
  let c₁ := applyFee m d W
  let c₂ := SlideBudget.actual (blockPath l a)
  let c₃ := SlideInstall.meterFee a l.fp
  let c₄ := SlideLLL.arraySteps (p := l.work) (by placed_install_bounds l) (tailBasis a)+SlideLLL.wrapperFee m (d-1)
  let c₅ := SlideBudget.actual (embedPath l a)
  let c₆ := SlideBudget.actual (tidyPath l a)
  have eq : fee l a=SlideInstall.denseFee a.coeff+(c₁+(c₂+(c₃+(c₄+(c₅+(c₆+0)))))) := by
    dsimp only [fee,arithmeticCost,c₁,c₂,c₃,c₄,c₅,c₆,W]; omega
  have cap := numericalRoom l.work m d
  rw [eq]
  unfold exit; rw [SlideInstall.install_model]
  apply SlideLink.paid SlideInstall.denseTexts _ (SlideInstall.keepPaid (start l a rp wp cnt)
    (by intro i hi; placed_kernel_bounds l) (fun _ h => h) (fun _ _ _ _ h => h))
  apply startPaid
  placed_kernel_step l advancePaid (paidApplyFrame l.product 0 1 2 20 21 (by decide) (by decide) (by decide) (by decide) (by decide)
    a.basis (C5.completion a.coeff))
  placed_kernel_step l advancePaid ((SlideBudget.paid_iff (blockPath l a) _).mpr le_rfl)
  placed_kernel_step l advancePaid (paidMeasure l a)
  placed_kernel_step l advancePaid (SlideLLL.installTail l a)
  placed_kernel_step l advancePaid ((SlideBudget.paid_iff (embedPath l a) _).mpr le_rfl)
  placed_kernel_step l advancePaid ((SlideBudget.paid_iff (tidyPath l a) _).mpr le_rfl)
  exact finishPaid (by placed_kernel_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
