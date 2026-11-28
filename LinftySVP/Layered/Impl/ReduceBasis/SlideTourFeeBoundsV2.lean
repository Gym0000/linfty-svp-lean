import LinftySVP.Layered.Impl.ReduceBasis.SlideShortProductFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideDualFrameFeesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideSquareFeesV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26

open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic

private def dualBound (m s : ℕ) :=
  let g := 1024*(s+2)^2
  let inc := 64*(s+2)^2+m+(4*(6*s*m+2*s+2)+3)+s+2
  let W := g+16*((s+(m+1)*inc)+inc+1)
  29+(Kern.gramSteps m m W+(5+(SlideDual.emitFee m m W+6)*m))

private theorem dualArray_le {m d} (B : Mat m d) (dim : d ≤ m) :
    SlideDual.arrayFee B ≤ dualBound m (C5.width B) := by
  simp only [SlideDual.arrayFee,dualBound,SlideDual.emitFee,SlideDual.columnFee,SlideDual.correctionFee,SlideSizeBounds.dataWidth,
    SlideSizeBounds.limit,SlideSizeBounds.increase,SlideGramSize.gramWidth,SlideGramSize.residualWidth,SlideVolume.volumeWidth,
    Kern.gramSteps,Kern.columnSteps,Kern.projSteps,Kern.axpySteps,Kern.coefSteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps,SlideArrayCost.dotFee]
  gcongr

private theorem dualRoom {m s : ℕ} (room : 5*m+8 ≤ s) :
    (100+60*(m+1)^2)+dualBound m s ≤ 8*(s+2)^8 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le room
  simp only [dualBound,SlideDual.emitFee,SlideDual.columnFee,SlideDual.correctionFee,Kern.gramSteps,Kern.columnSteps,
    Kern.projSteps,Kern.axpySteps,Kern.coefSteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps,SlideArrayCost.dotFee]
  ring_nf; omega

theorem widthRoom {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) : 5*m+8 ≤ C5.width B := by
  have h := SlideLLL.dimCharge B
  have p := ad.positive
  have dm := ad.columns_le_rows
  have k := Nat.size_pos.mpr p
  have k' := Nat.size_pos.mpr (by omega : 0 < m)
  have md : m ≤ m*d := Nat.le_mul_of_pos_right _ p
  omega

theorem reverseFunded {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) :
    reverseFee B ≤ 8*(C5.width B+2)^8 := by
  have ar := dualArray_le B ad.columns_le_rows
  have bill := dualRoom (widthRoom B ad)
  have mm := Nat.mul_le_mul_left m ad.columns_le_rows
  dsimp only [reverseFee,SlideFrameCopy.copyFee]; nlinarith

theorem returnFunded {d} (U : Change d) (pos : 0<d) (unit : IsUnit U.det) :
    returnFee U ≤ 8*(C5.width (intMatrixRat U)+2)^8 := by
  have full := Matrix.linearIndependent_cols_of_det_ne_zero (A := intMatrixRat U) (C5.ArithmeticProof.cast_unit U unit).ne_zero
  have bill := dualRoom (widthRoom (intMatrixRat U) ⟨pos,le_rfl,full⟩)
  have ar := dualArray_le (intMatrixRat U) le_rfl
  simp only [returnFee,SlideTransfer.frameFee,SlideTransfer.tableFee,show SlideTransfer.cellFee false=15 from rfl]; nlinarith

theorem mergePowers {a b : ℕ} : (max a b+2)^8 ≤ (a+2)^8+(b+2)^8 := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

/-- A product whose basis and change are measured by two different debits.
Only the larger of the two widths is needed for this four-power kernel. -/
theorem productFromTwo {m d W a b : ℕ} (ma : m ≤ a) (da : d ≤ a) (arg : W ≤ a+b) (large : 6 ≤ a) :
    applyFee m d W ≤ 4*(a+2)^8+4*(b+2)^8 := by
  let s := max a b
  have hb : b ≤ s := le_max_right ..
  have charge := SlideShort.applyFee_polynomial (W := 2*s) (X := W) (by omega : m ≤ 2*s) (by omega : d ≤ 2*s) (by omega)
  have p (x : ℕ) (gx : 6 ≤ x) : 500*(2*x+2)^4 ≤ 4*(x+2)^8 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le gx; ring_nf; omega
  have bound := charge.trans (p s (large.trans (le_max_left ..)))
  have join := mergePowers (a := a) (b := b)
  change (s+2)^8 ≤ _ at join
  omega

theorem meterBound (xs : List Meter) (n k : ℕ) (measure : (xs.map Meter.amount).sum=n) (length : xs.length ≤ k) :
    4+((xs.map Meter.timeBound).sum+29) ≤ 33+k*(100*(n+2)^3) := by
  have h := listCost xs n (fun x mem => measure ▸ List.single_le_sum (fun _ _ => Nat.zero_le _) x.amount (List.mem_map_of_mem mem))
  have cmp := Nat.mul_le_mul_right (100*(n+2)^3) length
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
