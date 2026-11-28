import LinftySVP.Layered.Impl.ReduceBasis.MVExactFrontDebitV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open RegisterBounds
open FasterSVP.GDD26 (FullColRank)

private def tidyProof : BankProof SlideTidy.code where
  tree := eval% lookupFor (numericInstructions SlideTidy.code) matrixEntry
  size := eval% (numericInstructions SlideTidy.code).length+1
  tested := by decide +kernel
  entry := by rfl

theorem tidy_bank {m d} (B : Mat m d) (U : Change d) (p : ℕ) (hp : 257 < p)
    (full : FullColRank B) (unit : IsUnit U.det) :
    let s := C5.tidy B U
    PaidRule (code SlideTidy.code) (LLL.owned p m d \ holes) (copiedOperands B U p)
      [reg 216 s.localOps,reg 217 s.peak,SlideMemory.change (LLL.uBase p m d) s.out] (SlideTidy.tidyFee B U) := by
  intro s
  exact tidyProof.sharpen (tidyRegsPaid B U p hp full unit) fun _ h =>
    matrix_holds hp ((scalar_holds ..).mp h.1) ((scalar_holds ..).mp h.2.1) ((scalar_holds ..).mp h.2.2.1)


end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
