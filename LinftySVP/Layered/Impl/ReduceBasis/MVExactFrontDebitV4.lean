import LinftySVP.Layered.Impl.ReduceBasis.MVExactInputRunV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactDescendingV4
import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFundingV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)

private def feeMajor (m d W : ℕ) := 27+(applyFee m d W+
  (3+(9+(1+((9+5*m)+(9+5*d)+6+SlideMeasure.cost m (rowFee d W))+(3+0)))))

theorem input_fee_eighth {m d W} (B : Mat m d) (U : Change d) (h : width B+width (intMatrixRat U) ≤ W) :
    inputFee B U ≤ 8*(W+2)^8 := by
  have wm : m ≤ width B := by unfold C5.width; omega
  have wd : d ≤ width B := by unfold C5.width; omega
  have bw : width B ≤ W := by omega
  have mW := wm.trans bw
  have dW := wd.trans bw
  have ms : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have ds : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  let M := (9+5*W)+(9+5*W)+6+SlideMeasure.cost W (rowFee W W)
  have mul : applyFee m d (width B+width (intMatrixRat U)) ≤ applyFee W W W := by
    simp only [applyFee,SlideFrameCopy.copyFee,SlideApply.productFee,SlideArrayCost.dotFee]
    gcongr
  have meter : matrixFee m d (width B) ≤ M := by
    dsimp only [M,matrixFee,SlideMeasure.cost,rowFee]
    gcongr <;> omega
  calc
    inputFee B U ≤ feeMajor W W W := by
      change 27+(applyFee m d _+((3+(9+(1+(matrixFee m d (width B)+(3+0)))))+0)) ≤
        27+(applyFee W W W+(3+(9+(1+M+(3+0)))))
      omega
    _ ≤ 8*(W+2)^8 := by
      simp only [feeMajor,applyFee,SlideFrameCopy.copyFee,SlideApply.productFee,SlideArrayCost.dotFee,
        rowFee,SlideMeasure.cost]
      ring_nf
      omega

/-- The last tidy model debit pays the actual tidy frame and all three
numerical exactInputs stages together, leaving at least three quarters. -/
theorem last_tidy_balance {m d} (B : Mat m d) (U : Change d) (ad : SlideOracleV2.Admissible B) :
    4*(tidyFrameFee B U+inputFee B (C5.tidy B U).out) ≤ (C5.tidy B U).work := by
  let W := SlideTidy.costArg B U
  have widthOut : width B+width (intMatrixRat (C5.tidy B U).out) ≤ W := by
    rw [SlideTidy.model]
    dsimp only [W,SlideTidy.costArg,C5.arithmetic]
    omega
  have input := input_fee_eighth B (C5.tidy B U).out widthOut
  have frame : tidyFrameFee B U ≤ 8*(W+2)^8 := SlideTidy.fundedFrame B U ad
  rw [SlideTidy.model]
  change 4*(tidyFrameFee B U+inputFee B (LLL.updated (C5.applyChange B U) U)) ≤ arithmeticFee W+0
  rw [SlideTidy.model] at input
  change inputFee B (LLL.updated (C5.applyChange B U) U) ≤ 8*(W+2)^8 at input
  unfold arithmeticFee; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
