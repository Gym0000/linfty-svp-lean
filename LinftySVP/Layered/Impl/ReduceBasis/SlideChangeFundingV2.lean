import LinftySVP.Layered.Impl.ReduceBasis.SlideGramDenominatorsV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideChangeFrameFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideProjectionFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLInitialFundingV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26

open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic

private theorem wholeWidth {d t} (A : Mat d d) (h : SlideGramSize.Common A t) :
    C5.width A ≤ 2*d+1+2*(2*d+1)+d*d*(6*t+3) := by
  have entries := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.entry i j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at entries
  have nd := Encoding.encNat_length_le_value d
  rw [C5.width,Encoding.size_eq_sum]; nlinarith

def factorArg (d s : ℕ) := s+(2*d+1+2*(2*d+1)+d*d*(6*(SlideGramSize.inverseWidth d s+s+d)+3))

theorem factor_le {d} (U Z : Change d) (unit : IsUnit U.det) {s : ℕ}
    (left : C5.width (intMatrixRat U) ≤ s) (combined : C5.width (intMatrixRat (combine U Z)) ≤ s) :
    C5.width (intMatrixRat U)+C5.width (intMatrixRat Z) ≤ factorArg d s := by
  let M := intMatrixRat U
  let P := intMatrixRat (combine U Z)
  have prod : P=M*(intMatrixRat Z) := by ext i j; simp [P,M,intMatrixRat,combine,Matrix.mul_apply]
  have restore : intMatrixRat Z=M⁻¹*P := by
    rw [prod,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (C5.ArithmeticProof.cast_unit U unit),Matrix.one_mul]
  have t := ((SlideGramSize.Common.input M).mono left).inv.mul ((SlideGramSize.Common.input P).mono combined)
  apply Nat.add_le_add left
  rw [restore]; exact wholeWidth _ t

private def overhead (d W : ℕ) :=
  200+2*SlideFrameCopy.copyFee (2*(d*d))+(5+(5+(64+6)*d+6)*d)+SlideProduct.productFee d W

private theorem wrappers_le (d W : ℕ) : embedFee d W ≤ overhead d W ∧ combineFee d W ≤ overhead d W := by
  have emb : SlideEmbed.tableFee d ≤ 5+(5+(64+6)*d+6)*d := by
    unfold SlideEmbed.tableFee; gcongr; exact SlideEmbed.cellBound
  have flat : SlideTransfer.frameFee false d d ≤ 12+(5+(5+(64+6)*d+6)*d) := by
    simp only [SlideTransfer.frameFee,SlideTransfer.tableFee,SlideTransfer.cellFee,Bool.false_eq_true,ite_false]
    gcongr <;> omega
  dsimp only [embedFee,combineFee,overhead]; omega

private theorem funded {d s : ℕ} (room : 3*d+6 ≤ s) : overhead d (factorArg d s) ≤ 4*(s+2)^8 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le room
  simp only [overhead,factorArg,SlideGramSize.inverseWidth,SlideProduct.productFee,SlideArrayCost.dotFee,SlideFrameCopy.copyFee]
  ring_nf; omega

/-- The operand omitted from a caller debit is recovered using the actual
unimodular left matrix and the combined output recorded by the following tidy. -/
theorem embeddedFunded {d} (U Z : Change d) (unit : IsUnit U.det) {s : ℕ}
    (left : C5.width (intMatrixRat U) ≤ s) (combined : C5.width (intMatrixRat (combine U Z)) ≤ s) (room : 3*d+6 ≤ s) :
    let w := C5.width (intMatrixRat U)+C5.width (intMatrixRat Z)
    embedFee d w ≤ 4*(s+2)^8 ∧ combineFee d w ≤ 4*(s+2)^8 := by
  intro w
  have raw := wrappers_le d w
  have up := factor_le U Z unit left combined
  have mono : overhead d w ≤ overhead d (factorArg d s) := by
    dsimp only [overhead,SlideProduct.productFee,SlideArrayCost.dotFee]; gcongr
  exact ⟨raw.1.trans (mono.trans (funded room)),raw.2.trans (mono.trans (funded room))⟩

theorem blockFraction {m d} {k : ℕ} (B : Mat m d) (ad : SlideOracleV2.Admissible B) (hk : k ≤ d) :
    SlideShort.blockFee B k ≤ 4*(C5.width B+2)^8 := by
  let s := C5.width B
  let fee (m s : ℕ) := SlideFrameCopy.copyFee (2*(m*m))+
    (9+(3+(3+(Kern.blockSteps m m m (1024*(s+2)^2)+(3+(SlideFrameCopy.copyFee (2*(m*m))+0))))))
  have ds := ad.columns_le_rows
  have km := hk.trans ds
  have major : SlideShort.blockFee B k ≤ fee m s := by
    simp only [SlideShort.blockFee,fee,SlideGramSize.gramWidth,SlideFrameCopy.copyFee,Kern.blockSteps,Kern.blockBodySteps,
      Kern.fillSteps,Kern.gramSteps,Kern.columnSteps,Kern.projSteps,Kern.coefSteps,Kern.axpySteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
    gcongr
  apply major.trans
  change fee m s ≤ 4*(s+2)^8
  have charge := SlideLLL.dimCharge B
  have md : m ≤ m*d := Nat.le_mul_of_pos_right _ ad.positive
  have room : 3*m+6 ≤ s := by
    have dp := Nat.size_pos.mpr ad.positive; have dp' := ad.positive; dsimp only [s]; omega
  generalize s=param at *
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le room
  simp only [fee,SlideFrameCopy.copyFee,Kern.blockSteps,Kern.blockBodySteps,Kern.fillSteps,Kern.gramSteps,
    Kern.columnSteps,Kern.projSteps,Kern.coefSteps,Kern.axpySteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  ring_nf; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
