import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic4Resources

/-! Dimension-sensitive bounds for the three tariffs surrounding the LLL
call. The block tariff is quadratic in the encoded input width; the two
matrix products are linear in their operand widths. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open C5 Preprocessing FasterSVP.GDD26 SlideGramSize
open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic

/-- Bound the whole encoding directly from entry magnitudes and their
common denominator. The cell count stays separate from the word width. -/
theorem install_common_width {r k p w} {B : Mat r k} (h : Common B w)
    (hr : r ≤ p) (hk : k ≤ p) (cells : r*k ≤ p) (hw : 3 ≤ w) :
    width B+2 ≤ 10*(p+1)*w := by
  have entries := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.entry i j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at entries
  rw [C5.width,Encoding.size_eq_sum]
  have row := Encoding.encNat_length_le_value r
  have col := Encoding.encNat_length_le_value k
  nlinarith [Nat.mul_le_mul_left p hw]

/-- Recover the right operand of the embedded product from the left
unimodular factor and the product retained for tidy. -/
theorem install_factor_common {d h s} (U Z : Change d) (unit : IsUnit U.det)
    (left : Common (intMatrixRat U) h) (out : Common (intMatrixRat (combine U Z)) s) :
    Common (intMatrixRat Z) (inverseWidth d h+s+d) := by
  have product : intMatrixRat (combine U Z) = intMatrixRat U * intMatrixRat Z := by
    ext i j; simp [intMatrixRat,combine,Matrix.mul_apply]
  have recover : intMatrixRat Z = (intMatrixRat U)⁻¹ * intMatrixRat (combine U Z) := by
    rw [product,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (C5.ArithmeticProof.cast_unit U unit),Matrix.one_mul]
  rw [recover]
  exact left.inv.mul out

/-- Both copies and the complete Gram and projection loops in blockFee. -/
theorem install_block_price {m d k} (B : Mat m d) (hm : 1 ≤ m) (hk : k ≤ d) :
    SlideShort.blockFee B k ≤ 1000000*(m*d+1)*(d+1)*(width B+2)^2 := by
  have mono : SlideShort.blockFee B k ≤ SlideShort.blockFee B d := by
    simp only [SlideShort.blockFee,SlideFrameCopy.copyFee,Kern.blockSteps,Kern.blockBodySteps,Kern.loopSteps]
    gcongr
  apply mono.trans
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [SlideShort.blockFee,SlideGramSize.gramWidth,SlideFrameCopy.copyFee,Kern.blockSteps,
    Kern.blockBodySteps,Kern.fillSteps,Kern.gramSteps,Kern.columnSteps,Kern.projSteps,Kern.coefSteps,
    Kern.axpySteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  generalize width B = x
  ring_nf
  omega

/-- The initial multiplication and the frame around the free-tail LLL. -/
theorem install_apply_wrapper_price {m d k} (w : ℕ) (hm : 1 ≤ m) (hk : k ≤ d) :
    SlideMemory.applyFee m d w + SlideLLL.wrapperFee m k ≤ 1000*(m*d+1)*(d+1)*(w+1) := by
  have mono : SlideLLL.wrapperFee m k ≤ SlideLLL.wrapperFee m d := by
    simp only [SlideLLL.wrapper_eq]; gcongr
  apply (Nat.add_le_add_left mono _).trans
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [SlideLLL.wrapper_eq,SlideMemory.applyFee,SlideFrameCopy.copyFee,SlideApply.productFee,
    SlideArrayCost.dotFee]
  ring_nf
  omega

/-- Materialising the embedded change and multiplying it into the completion. -/
theorem install_embed_price (d w : ℕ) :
    SlideMemory.embedFee d w ≤ 1000*(d*d+1)*(d+1)*(w+1) := by
  have cells : SlideEmbed.tableFee d ≤ 5+(5+(64+6)*d+6)*d := by
    unfold SlideEmbed.tableFee
    gcongr
    exact SlideEmbed.cellBound
  simp only [SlideMemory.embedFee,SlideFrameCopy.copyFee,SlideProduct.productFee,SlideArrayCost.dotFee]
  ring_nf at cells ⊢
  omega

/-- Dimension terms available even in the last, one-column install. -/
theorem install_tidy_room {m d} (M : Mat m d) (F : Change d) (hd : 0 < d) (hm : d ≤ m) :
    10*(m*d+1) ≤ SlideTidy.costArg M F+2 ∧ 20*(d+1) ≤ SlideTidy.costArg M F+2 := by
  have a := SlideLLL.dimCharge M
  have b := SlideLLL.dimCharge (C5.applyChange M F)
  have c := SlideLLL.dimCharge (intMatrixRat F)
  have e := SlideLLL.dimCharge (intMatrixRat (LLL.updated (C5.applyChange M F) F))
  have md : d ≤ m*d := Nat.le_mul_of_pos_left _ (hd.trans_le hm)
  have dd : d ≤ d*d := Nat.le_mul_of_pos_right _ hd
  dsimp only [SlideTidy.costArg]
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
