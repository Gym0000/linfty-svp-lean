import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLInitialFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLFrozenFee
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicCoreFundingV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26

/-- One quarter of the prefix matrix arithmetic charge funds the complete
GS table with cslide's actual intermediate operand widths. -/
theorem gram_quarter {m d} (B : Mat m d) (hm : 0 < m) (hd : 0<d) :
    4*Kern.gramSteps m d (SlideGramSize.gramWidth B) ≤ arithmeticFee (width B) := by
  let X := C5.width B+2
  have shape := SlideLLL.dimCharge B
  have dmd : d ≤ m*d := by simpa using Nat.mul_le_mul_right d hm
  have floor : 10≤X := by dsimp only [X]; omega
  have pair : (m+1)*(d+1)≤X := by dsimp only [X]; nlinarith only [shape]
  have rank : 4*(d+1)≤X := by dsimp only [X]; omega
  let W := SlideGramSize.gramWidth B
  have grow : Kern.gramSteps m d W ≤ 400*(m+1)*(d+1)^2*(W+1) := by
    unfold Kern.gramSteps Kern.columnSteps Kern.projSteps Kern.coefSteps Kern.axpySteps Kern.dotSteps Kern.binSteps Kern.loopSteps
    ring_nf; omega
  have wBound : W+1≤1025*X^2 := by
    have := Nat.one_le_pow 2 X (by omega)
    change 1024*X^2+1≤_; omega
  have bound := Nat.mul_le_mul (Nat.mul_le_mul pair rank) wBound
  have factor : 410000≤64*X^4 := by have := Nat.pow_le_pow_left floor 4; norm_num at this; omega
  change 4*Kern.gramSteps m d W≤64*X^8
  calc
    _ ≤ 400*(((m+1)*(d+1))*(4*(d+1))*(W+1)) := by nlinarith only [grow]
    _ ≤ 400*((X*X)*(1025*X^2)) := Nat.mul_le_mul_left _ bound
    _ ≤ (64*X^4)*X^4 := by simpa only [show 400*((X*X)*(1025*X^2))=410000*X^4 by ring] using Nat.mul_le_mul_right (X^4) factor
    _ = _ := by ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
