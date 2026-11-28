import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLCharge
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLRule

/-! The remaining LLL obligations in their final form: the start phase,
the swap branch, and the bad-pair choice `LLLCache.code` at every visited
state, plus the explicit word widths of each visited state. The pass and stop
fields of `LLLParts` are discharged (`passChooseT`, `stopT`). -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern
open SlideMemory (Slice Known reg field change basis)

/-- Word widths of one visited state used by the discharged pieces. -/
structure VisitWidths (X W W' : ℕ) {m d : ℕ} (B A : Mat m d) (U : Change d) (ops pk : ℕ) : Prop where
  wA : ∀ i j, Rational.Width (A i j) X
  wC : ∀ i j, Rational.Width (reduceSuffix A 0 i j) X
  wV : ∀ i j, Rational.Width (LLL.updated A U i j : ℚ) X
  wW : bits ((LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U) : ℕ) : ℤ) ≤ X
  wd : Widths m W X
  SW : SizeWidth A 0 W
  uw : ∀ i j, Rational.Width (U i j : ℚ) W'
  rw' : ∀ i j, Rational.Width (sizeReductionChange A 0 i j : ℚ) W'
  hD : 1+d*(2*W'+1) ≤ X
  wF : bits ((ops+1+arithmeticFee (LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U)) : ℕ) : ℤ) ≤ X
  wpk : bits (pk : ℤ) ≤ X
  wdiff : bits ((LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U) : ℤ)-pk) ≤ X


end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
