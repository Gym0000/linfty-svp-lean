import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLParentAllocation
import LinftySVP.Layered.Impl.ReduceBasis.SlideDualMoveFinish
import LinftySVP.Layered.Impl.ReduceBasis.SlidePlacedInstallRun

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

/-- The actual nested install operand, with the pointers and ledger present
immediately after the five measured widths. No arrayFunded premise. -/
theorem installTail {m d} (l : SlidePlacedInstall.Layout m d) (a : SlidePort.Args m d) :
    let B := SlideInstall.tailBasis a
    let n := d-1
    let fp := l.fp
    let p := l.work
    let w := SlideInstall.measureArg a
    let src := SlideInstall.projectedBasis l.base m d
    let dst := SlideInstall.tailChange l.base m d
    let r := C5.lll B
    PaidRule (SlideMatrices.lll 0 18 22 23) (lllArea fp p m n dst)
      [reg 3 fp,field fp 0 m,field fp 18 n,field fp 22 src,field fp 23 dst,field fp 11 p,
       field fp 12 (arithmeticFee w),field fp 13 w,basis src B]
      [change dst r.out,field fp 12 (arithmeticFee w+r.localOps),field fp 13 (max w r.peak)]
      (arraySteps (show 257<p by dsimp only [p]; placed_install_bounds l) B+wrapperFee m n) := by
  intro B n fp p w src dst r
  apply frame _ _ _ _ _ _ _ _ _ _ _ l.high (by dsimp only [fp,p]; placed_install_bounds l)
  · exact ⟨⟨by dsimp only [src]; placed_install_bounds l,Or.inr (by dsimp only [src,fp,SlideCalls.frameWords]; placed_install_bounds l)⟩,
      by dsimp only [src,p,n]; placed_install_bounds l⟩
  · exact ⟨⟨by dsimp only [dst]; placed_install_bounds l,Or.inr (by dsimp only [dst,fp,SlideCalls.frameWords]; placed_install_bounds l)⟩,
      by dsimp only [dst,p,n]; placed_install_bounds l⟩
  all_goals decide

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
