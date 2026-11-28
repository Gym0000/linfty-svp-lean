import LinftySVP.Layered.Proofs.C5.WorkBitsPower
import LinftySVP.Layered.Proofs.C5.WorkBitsTrace

namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial
open private PrimitivePrice PrimitivePrice.weaken primitiveTotal feePolynomial productSize inverseSize
  coordinateSize basisSize changesSize vectorWidth coefficientExponent product_size_bound
  embed_width return_width reverse_dual_width block_width changed_widths ColumnBound matrix_entries_width single_encoding
  from LinftySVP.Layered.Proofs.C5.Cost

/-- One primitive operation at its actual operand width. -/
theorem primitive {x} (hx : Large x) : PrimitivePrice x (x^256) := by
  apply PrimitivePrice.weaken (primitive_price_explicit x)
  simp only [primitiveTotal,feePolynomial,productSize,coordinateSize,inverseSize,vectorWidth,
    coefficientExponent,changesSize,basisSize,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X]
  cwork_bound hx

/-- Using the original dimensions in a matrix product adds a fixed number
of powers to the larger operand bound. -/
theorem product_width {x i j m d r} (hx : Large x) (A : Mat m d) (B : Mat d r)
    (hm : m ≤ x) (hd : d ≤ x) (hr : r ≤ x) (ha : width A ≤ x^i) (hb : width B ≤ x^j) :
    width (A*B) ≤ x^(max i j + 16) := by
  have sa : size A ≤ x^i := by unfold width at ha; omega
  have sb : size B ≤ x^j := by unfold width at hb; omega
  have h := product_size_bound A B hm hd hr sa sb
  change m+r+size (A*B)+1 ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add_left h _) 1).trans
  unfold productSize
  cwork_bound hx

theorem embed_bound {d r x i} (hx : Large x) (p : ℕ) (U : Change r) (hd : d ≤ x)
    (hw : width (intMatrixRat U) ≤ x^i) : width (intMatrixRat (embed (d := d) p U)) ≤ x^(i+16) := by
  have h := matrix_entries_width (b := x^i+10) hd (intMatrixRat (embed (d := d) p U)) hd (by
    intro a b
    change (encRat ((embed p U a b:ℤ):ℚ)).length ≤ _
    unfold embed
    split
    · rename_i t
      have e := single_encoding (intMatrixRat U) ⟨_,t.2.1⟩ ⟨_,t.2.2.2⟩
      exact e.trans (by unfold width at hw; omega)
    · split <;> norm_num [Encoding.encRat_length])
  exact h.trans (by cwork_bound hx)

theorem return_bound {d x i} (hx : Large x) (U : Change d) (hu : IsUnit U.det)
    (w : width (intMatrixRat U) ≤ x^i) : width (intMatrixRat (returnDual U)) ≤ x^(10*(i+1)+20) := by
  apply (return_width U hu w).trans
  unfold inverseSize
  cwork_bound hx

theorem reverse_bound {m d x i} (hx : Large x) (B : Mat m d) (h : FullColRank B)
    (w : width B ≤ x^i) : width (reverseDual B) ≤ x^(16*(i+1)+32) := by
  apply (reverse_dual_width B h w).trans
  unfold productSize inverseSize
  cwork_bound hx

theorem block_bound {m d x i} (hx : Large x) (B : Mat m d) (h : FullColRank B)
    (w : width B ≤ x^i) (p r : ℕ) (inside : p+r ≤ d) :
    width (block B p r) ≤ x^(14*i+8) := by
  apply (block_width B h w p r inside).trans
  cwork_bound hx

theorem change_bound {m d x i j} (hx : Large x) (B : Mat m d) (h : FullColRank B)
    (U : Change d) (ws : width B ≤ x^i) (mag : ColumnBound (applyChange B U) (x^j)) :
    width (applyChange B U) + width (intMatrixRat U) ≤ x^(20*(i+1)+j+64) := by
  apply (changed_widths B h U ws mag).trans
  unfold changesSize basisSize coordinateSize productSize inverseSize
  cwork_bound hx

end LinftySVP.Layered.Main.C5.WorkBits
