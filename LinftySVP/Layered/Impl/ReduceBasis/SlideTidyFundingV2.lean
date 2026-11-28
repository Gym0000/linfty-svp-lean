import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFrameFeesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLNumericalV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidy
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost SlideMemory Preprocessing FasterSVP.GDD26

private def bound (m s : ℕ) :=
  let G := 1024*(s+2)^2
  let inc := 64*(s+2)^2+m+(4*(6*s*m+2*s+2)+3)+s+2
  let W := G+16*((s+(m+1)*inc)+inc+1)
  let U := 6*(SlideGramSize.inverseWidth m (s+s+m)+s+m+s+m)+3+W
  let meter := (32+5*(m+m))+(5+((5+((51+10*s)+6)*m)+6)*m)
  let changeFee := Kern.applySteps m m (s+s)+SlideLLL.tableFee m m 16
  let reduceFee := Kern.sizeSteps m m W+(SlideLLL.tableFee m m (dotFee m U)+SlideLLL.tableFee m m 16)
  let innerFee := 29+(1+(meter+1+(changeFee+(meter+1+(meter+1+(reduceFee+(meter+1+8)))))))
  let copyFee := SlideFrameCopy.copyFee (2*(m*m))
  38+(3+(copyFee+(copyFee+(9+(innerFee+(15+(copyFee+0)))))))

private theorem upper {m d} (B : Mat m d) (U : Change d) (dim : d ≤ m) :
    tidyFrameFee B U ≤ bound m (costArg B U) := by
  let A := applyChange B U
  let V := LLL.updated A U
  let s := costArg B U
  have wb : C5.width B ≤ s := by dsimp only [s,costArg]; omega
  have wa : C5.width A ≤ s := by dsimp only [s,costArg,A]; omega
  have wu : C5.width (intMatrixRat U) ≤ s := by dsimp only [s,costArg]; omega
  have wv : C5.width (intMatrixRat V) ≤ s := by dsimp only [s,costArg,A,V]; omega
  have ms : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have ds : d.size ≤ m := (Nat.size_le.mpr (Nat.lt_two_pow_self : d<2^d)).trans dim
  simp only [tidyFrameFee,tidyFee,bound,SlideLLL.transformWidth,SlideSizeBounds.dataWidth,SlideSizeBounds.limit,
    SlideSizeBounds.increase,SlideVolume.volumeWidth,SlideGramSize.gramWidth,SlideGramSize.residualWidth,
    SlideGramSize.inverseWidth,SlideLLL.widthFee,LLL.transpose_width,SlideLLL.tableFee,dotFee,SlideFrameCopy.copyFee,
    Kern.sizeSteps,Kern.cacheSteps,Kern.makeSteps,Kern.reduceSteps,Kern.descentSteps,Kern.stepSteps,Kern.applySteps,
    Kern.roundedSteps,Kern.gramSteps,Kern.columnSteps,Kern.projSteps,Kern.axpySteps,Kern.coefSteps,
    Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  gcongr <;> first | exact ms | exact ds | exact dim | exact wb | exact wa | exact wu | exact wv

private theorem bound_le {m s : ℕ} (room : 8*m+12 ≤ s) : bound m s ≤ 8*(s+2)^8 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le room
  simp only [bound,SlideGramSize.inverseWidth,SlideLLL.tableFee,dotFee,SlideFrameCopy.copyFee,Kern.sizeSteps,Kern.cacheSteps,
    Kern.makeSteps,Kern.reduceSteps,Kern.descentSteps,Kern.stepSteps,Kern.applySteps,Kern.roundedSteps,Kern.gramSteps,
    Kern.columnSteps,Kern.projSteps,Kern.axpySteps,Kern.coefSteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  ring_nf; omega

/-- One eighth of tidy's own arithmetic fee suffices for all four meters,
both basis transforms, the descending pass and the enclosing frame. -/
theorem fundedFrame {m d} (B : Mat m d) (U : Change d) (ad : SlideOracleV2.Admissible B) :
    tidyFrameFee B U ≤ 8*(costArg B U+2)^8 := by
  apply (upper B U ad.columns_le_rows).trans
  apply bound_le
  have hB := SlideLLL.dimCharge B
  have hA := SlideLLL.dimCharge (applyChange B U)
  have hU := SlideLLL.dimCharge (intMatrixRat U)
  have hV := SlideLLL.dimCharge (intMatrixRat (LLL.updated (applyChange B U) U))
  have md : m ≤ m*d := Nat.le_mul_of_pos_right _ ad.positive
  dsimp only [costArg]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidy
