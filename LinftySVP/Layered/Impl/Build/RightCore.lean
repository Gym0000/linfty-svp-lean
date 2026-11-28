import LinftySVP.Layered.Impl.Candidate
import LinftySVP.Layered.Impl.Build.RightCoset

/-! Reuse the physical integer Gram/adjugate kernel. A right-child calculation needs
its signed scalar and every numerator, before reducing any of them modulo that scalar. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit Candidate Candidate.IntegerPreimage
open scoped Matrix BigOperators Classical
open private IntegerPreimage.KernelRegs.gram IntegerPreimage.KernelRegs.adj IntegerPreimage.KernelRegs.product IntegerPreimage.KernelRegs.normal IntegerPreimage.KernelRegs.dim IntegerPreimage.KernelRegs.one IntegerPreimage.KernelRegs.zero
  IntegerPreimage.matrix_vec_magnitude
  IntegerPreimage.multiply_magnitude
  IntegerPreimage.product_after_bank
  IntegerPreimage.mul_vec_injective
  IntegerPreimage.ProductPlan.frame
  IntegerPreimage.rectangle_product
  IntegerPreimage.product_in_kernel
  IntegerPreimage.productWithCells
  IntegerPreimage.rectangular_room
  IntegerPreimage.scaled_magnitude
  IntegerPreimage.KernelRegs.keep
  IntegerPreimage.fullKernelCells
  IntegerPreimage.productScratch
  IntegerPreimage.build_adj_spec
  IntegerPreimage.rectanglePlan
  IntegerPreimage.makeNormalRhs
  IntegerPreimage.matrixAt_keep
  IntegerPreimage.vectorAt_keep
  IntegerPreimage.productCells
  IntegerPreimage.within_power
  IntegerPreimage.gram_and_rhs
  IntegerPreimage.scaleFactor
  IntegerPreimage.scaled_gram
  IntegerPreimage.productAddr
  IntegerPreimage.productWith
  IntegerPreimage.ProductRoom
  IntegerPreimage.rect_vector
  IntegerPreimage.times_power
  IntegerPreimage.load_factor
  IntegerPreimage.adjust_gram
  IntegerPreimage.adjustCells
  IntegerPreimage.KernelRegs
  IntegerPreimage.normalAddr
  IntegerPreimage.adjust_low
  IntegerPreimage.numerator
  IntegerPreimage.magnitude
  IntegerPreimage.adjustFee
  IntegerPreimage.MatrixAt
  IntegerPreimage.VectorAt
  IntegerPreimage.adjWidth
  IntegerPreimage.gramAddr
  IntegerPreimage.makeGram
  IntegerPreimage.buildAdj
  IntegerPreimage.solveFee
  IntegerPreimage.buildFee
  IntegerPreimage.areaEnd
  IntegerPreimage.adjAddr
  IntegerPreimage.gram
  from LinftySVP.Layered.Impl.Candidate

def quotientProducts : Text :=
  .seq (IntegerPreimage.productWith 45 47 48 7 4 4 7 4 4) (.seq (block [.load 54 48]) (IntegerPreimage.productWith 47 46 48 7 4 4 4 7 4))
def code : Text := .seq (.seq IntegerPreimage.makeGram IntegerPreimage.makeNormalRhs) (.seq IntegerPreimage.buildAdj quotientProducts)
def denominator {n} (C : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n) := IntegerPreimage.scaleFactor C hn
def numerators {n} (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) := IntegerPreimage.numerator C y

/-- The common scalar and output vector solve the same integer system. -/
theorem equation {n} (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) (hn : 0 < n) (det : C.det ≠ 0) :
    denominator C hn ≠ 0 ∧ C.mulVec (numerators C y) = denominator C hn • y := by
  obtain ⟨hd,hs⟩ := IntegerPreimage.scaled_gram C det hn
  refine ⟨hd,IntegerPreimage.mul_vec_injective Cᵀ (by rwa [Matrix.det_transpose]) ?_⟩
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_smul]
  change (IntegerPreimage.gram C).mulVec ((scaledAdj (IntegerPreimage.gram C) (n-1)).mulVec (Cᵀ.mulVec y)) = _
  rw [Matrix.mulVec_mulVec,hs,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

abbrev Registers := IntegerPreimage.KernelRegs
abbrev workspaceEnd := IntegerPreimage.areaEnd
abbrev outputPtr := IntegerPreimage.productAddr
abbrev charge := IntegerPreimage.solveFee
abbrev width (n T : ℕ) := 2*((n+2)*IntegerPreimage.adjWidth (2*T+n) n)+n+1

end LinftySVP.Layered.Main.Impl.Build.RightCore
