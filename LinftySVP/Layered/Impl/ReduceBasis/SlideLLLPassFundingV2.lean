import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLPassChargesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLInitialFundingV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 Kern SlideArrayCost LLL Preprocessing FasterSVP.GDD26

private def passBound (m s : ℕ) :=
  let G := 1024*(s+2)^2
  let V := 6*s*m+2*s+2
  let inc := 64*(s+2)^2+m+(4*V+3)+s+2
  let W := G+16*((s+(m+1)*inc)+inc+1)
  let U := 6*(SlideGramSize.inverseWidth m (s+s+m)+s+m+s+m)+3+W
  let meter := (32+5*(m+m))+(5+((5+((51+10*s)+6)*m)+6)*m)
  let cache := 5+((2+(dotFee m G+(11+(16+(16+16)))))+6)*m
  let body := sizeSteps m m W+(tableFee m m (dotFee m U)+
    (tableFee m m 16+(tableFee m m 16+(cache+(3+(37*m+8+2))))))
  meter+(2+(body+(meter+(2+(meter+(1+12))))))

private theorem pass_le {m d} (B A : Mat m d) (U : Change d) (dim : d ≤ m) :
    let C := reduceSuffix A 0
    let V := updated A U
    let s := chargeWidth B A C V
    passFee B A U ≤ passBound m s := by
  intro C V s
  have wb : C5.width B ≤ s := by dsimp only [s,chargeWidth]; omega
  have wa : C5.width A ≤ s := by dsimp only [s,chargeWidth]; omega
  have wc : C5.width C ≤ s := by dsimp only [s,chargeWidth]; omega
  have wv : C5.width (intMatrixRat V) ≤ s := by dsimp only [s,chargeWidth]; omega
  have ms : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have ds : d.size ≤ m := (Nat.size_le.mpr (Nat.lt_two_pow_self : d<2^d)).trans dim
  have tail : d-1 ≤ m := (Nat.sub_le ..).trans dim
  simp only [passFee,iterationFee,passBound,transformWidth,SlideSizeBounds.dataWidth,SlideSizeBounds.limit,
    SlideSizeBounds.increase,SlideVolume.volumeWidth,SlideGramSize.gramWidth,SlideGramSize.residualWidth,
    SlideGramSize.inverseWidth,widthFee,LLL.transpose_width,LLLCache.buildFee,tableFee,dotFee,
    Kern.sizeSteps,Kern.cacheSteps,Kern.makeSteps,Kern.reduceSteps,Kern.descentSteps,Kern.stepSteps,
    Kern.roundedSteps,Kern.gramSteps,Kern.columnSteps,Kern.projSteps,Kern.axpySteps,Kern.coefSteps,
    Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  gcongr <;> first | exact ms | exact ds | exact dim | exact tail | exact wb | exact wa | exact wc | exact wv

private theorem passFits {m s : ℕ} (le : 3*m+12 ≤ s) :
    passBound m s+(4+swapFee m m)+12 ≤ arithmeticFee s := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [passBound,SlideGramSize.inverseWidth,tableFee,dotFee,Kern.sizeSteps,Kern.cacheSteps,Kern.makeSteps,
    Kern.reduceSteps,Kern.descentSteps,Kern.stepSteps,Kern.roundedSteps,Kern.gramSteps,Kern.columnSteps,
    Kern.projSteps,Kern.axpySteps,Kern.coefSteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps,swapFee,arithmeticFee]
  ring_nf; omega

theorem passFunded {m d p} (hp : 257<p) (B A : Mat m d) (U : Change d)
    (full : FullColRank B) (eqA : A=C5.applyChange B U) (af : FullColRank A) (n ops pk : ℕ) :
    let w := chargeWidth B A (reduceSuffix A 0) (updated A U)
    passSteps hp B A U n ops pk+(4+swapFee m d)+12 ≤ arithmeticFee w := by
  intro w
  have dim : d ≤ m := by simpa only [Module.finrank_pi,Fintype.card_fin] using full.fintype_card_le_finrank
  have hB := dimCharge B
  have hA := dimCharge A
  have hC := dimCharge (reduceSuffix A 0)
  have hV := dimCharge (intMatrixRat (updated A U))
  have room : 3*m+12 ≤ w := by dsimp only [w,chargeWidth]; omega
  have actual := kernelSteps_le (chargedPath hp (fun _ => none) B A U (n+1) (ops+1) pk)
    (passPaid hp _ B A U full eqA af (n+1) (ops+1) pk)
  change passSteps hp B A U n ops pk ≤ passFee B A U at actual
  have paid : passFee B A U ≤ passBound m w := pass_le B A U dim
  have swaps : swapFee m d ≤ swapFee m m := by unfold swapFee; omega
  have f := passFits room
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
