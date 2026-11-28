import LinftySVP.Layered.Impl.Candidate
import LinftySVP.Layered.Impl.Grid.Inverse

/-! The scaled Gram adjugate can be used for all columns of the inverse at
once. The matrix C*Q is formed in row-major order and transposed on the way
to the coefficient buffer. Its scalar is read from the actual G*Q product. -/

namespace LinftySVP.Layered.Main.Impl.Grid.Gram
open Algorithm Structured Model Kit
open scoped Matrix
open Candidate (IntegerPreimage.scaledAdj)
open private Candidate.IntegerPreimage.gram Candidate.IntegerPreimage.scaleFactor
  Candidate.IntegerPreimage.scaled_gram Candidate.IntegerPreimage.makeGram
  Candidate.IntegerPreimage.buildAdj Candidate.IntegerPreimage.adjProduct
  Candidate.IntegerPreimage.productWith Candidate.IntegerPreimage.multiplyDenominators
  Candidate.IntegerPreimage.scaleArray from LinftySVP.Layered.Impl.Candidate

def normal {n} (C : ZMat n) : ZMat n := Cᵀ*C
def adj {n} (C : ZMat n) := Candidate.IntegerPreimage.scaledAdj (normal C) (n-1)
def signed {n} (C : ZMat n) (hn : 0 < n) := (normal C * adj C) ⟨0,hn⟩ ⟨0,hn⟩
def inverseNum {n} (C : ZMat n) := (C*adj C)ᵀ

private theorem cancel_left {n} (A B C : ZMat n) (nz : A.det ≠ 0) (eqn : A*B = A*C) : B=C := by
  have e := congrArg (fun M : ZMat n => A.adjugate*M) eqn
  simp only [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,one_mul] at e
  ext i j
  exact mul_left_cancel₀ nz (congrArg (fun M : ZMat n => M i j) e)

theorem inverse_law {n} (C : ZMat n) (hn : 0 < n) (nz : C.det ≠ 0) :
    signed C hn ≠ 0 ∧ C * inverseNum C = signed C hn • 1 := by
  obtain ⟨ns,h⟩ := Candidate.IntegerPreimage.scaled_gram C nz hn
  change normal C * adj C = signed C hn • 1 at h
  have left : inverseNum C * C = signed C hn • 1 := by
    have ht := congrArg Matrix.transpose h
    simp only [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_one] at ht
    simpa only [inverseNum,normal,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc] using ht
  refine ⟨ns,?_⟩
  -- Right cancellation follows by transposing and multiplying by the adjugate.
  have e : (C * inverseNum C)*C = (signed C hn • (1:ZMat n))*C := by
    rw [Matrix.mul_assoc,left,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
  apply Matrix.transpose_injective
  apply cancel_left Cᵀ _ _ (by simpa using nz)
  simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose e

def form {n} (d : GridData n) (hn : 0 < n) (nz : d.gamma.basis.det ≠ 0) : IntegerForm d :=
  let C := Prime.Prepare.integers d.gamma.basis
  let h := inverse_law C hn (cleared_det nz)
  formOfProduct d nz (inverseNum C) (signed C hn) h.1 h.2

/-- The input pair stream is in register 51, its length in 50, and the
destination for integer entries in 43. Register 49 is initially one. -/
def clearBasis : Text := .seq (Candidate.IntegerPreimage.multiplyDenominators 51 50)
  (Candidate.IntegerPreimage.scaleArray 51 43 50)

/-- C, G, Q and G*Q occupy disjoint buffers from the candidate kernel.
Register 189 receives the signed scalar before G is overwritten by C*Q. -/
def products : Text := .seq Candidate.IntegerPreimage.makeGram
  (.seq Candidate.IntegerPreimage.buildAdj (.seq Candidate.IntegerPreimage.adjProduct
    (.seq (block [.load 189 48]) (Candidate.IntegerPreimage.productWith 43 47 45 7 4 4 7 7 7))))

end LinftySVP.Layered.Main.Impl.Grid.Gram
