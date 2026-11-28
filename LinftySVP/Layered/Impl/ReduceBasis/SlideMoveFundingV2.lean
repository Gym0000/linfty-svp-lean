import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveArithmeticV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideDualFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveChargesV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26

open private C5.primal_unit_all C5.dualMove_unit_all C5.embed_unit C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide

private theorem moveBill {m d} (o : Oracle) (B : Mat m d) (U : Change d) (i n : ℕ) (b : Bool) :
    let C := C5.applyChange B U
    let A := C5.block C i n
    let r := SlideMove.subRun o A b
    let Z := combine U (embed i r.out)
    (C5.moveAt o B U i n b).work=arithmeticFee (SlideMove.widthArg B C A U)+r.work+(C5.tidy B Z).work := by
  intro C A r Z
  rw [SlideMove.model]
  simp only [Run.work,SlideHistory.tidy_calls,List.map_nil,List.sum_nil,Nat.add_zero]
  dsimp only [C,A,r,Z]; omega

private theorem prefixActual {m d n h} (B : Mat m d) (U : Change d) (l : SlideMove.Layout m d n h)
    (i : ℕ) (b : Bool) (ad : SlideOracleV2.Admissible B) (unit : IsUnit U.det) (dim : n ≤ d) :
    let C := C5.applyChange B U
    let A := C5.block C i n
    let W := SlideMove.widthArg B C A U
    SlideBudget.actual (SlideMove.project l B U i b) ≤ 8*(W+2)^8 := by
  intro C A W
  have cf : SlideOracleV2.Admissible C := ⟨ad.positive,ad.columns_le_rows,fullColRank_mul_intMatrix _ ad.independent _ unit⟩
  have pay := (SlideBudget.paid_iff (SlideMove.project l B U i b) _).mp (SlideMove.projectPaid l B U i b cf.independent)
  have sum : ((SlideMove.meters l B C A U).map Meter.amount).sum=W := by
    have eq : SlideWire.changeGrid U=(intMatrixRat U).transpose := rfl
    simp [SlideMove.meters,W,SlideMove.widthArg,eq,Meter.amount,LLL.transpose_width,Nat.add_assoc]
  have meters := meterBound _ W 4 sum (by simp [SlideMove.meters])
  have wb : width B ≤ W := by dsimp [W,SlideMove.widthArg]; omega
  have wc : width C+2 ≤ W+2 := by dsimp [W,SlideMove.widthArg]; omega
  have comp := SlideShort.applyFee_polynomial (m := m) (d := d) (W := W) (X := width B+width (intMatrixRat U))
    (by dsimp [C5.width] at wb; omega) (by dsimp [C5.width] at wb; omega) (by dsimp [W,SlideMove.widthArg]; omega)
  have block := (blockFraction C cf dim).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left wc 8))
  have large : 6 ≤ W := (by have := widthRoom B ad; omega)
  have poly (z : ℕ) (h : 6 ≤ z) : 500*(z+2)^4+33+4*(100*(z+2)^3) ≤ 4*(z+2)^8 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h; ring_nf; omega
  have spare := poly W large
  change SlideBudget.actual (SlideMove.project l B U i b) ≤ applyFee m d (width B+width (intMatrixRat U))+
    (SlideShort.blockFee C n+(4+(((SlideMove.meters l B C A U).map Meter.timeBound).sum+29)+0)) at pay
  omega

def callerReserve (d : ℕ) := 166+13+SlideSweep.frameReserve d

private theorem controller {d s : ℕ} (dim : d ≤ s) (large : 6 ≤ s) :
    276+callerReserve d ≤ 4*(s+2)^8 := by
  have sq := Nat.mul_le_mul dim dim
  have pay (n : ℕ) (hn : 6 ≤ n) : 276+(166+13+(26+(25+10*(2*(n*n)))+6)) ≤ 4*(n+2)^8 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hn; ring_nf; omega
  have b := pay s large
  simp only [callerReserve,SlideSweep.frameReserve,SlideFrameCopy.copyFee]; omega

/-- Each actual move covers its query advance, its embedding and tidy, the
sweep frame, and two explicit reserves for its tour's candidate products. -/
theorem moveFunded {m d n hist} (o : Oracle) (B : Mat m d) (U : Change d) (l : SlideMove.Layout m d n hist)
    (i : ℕ) (b : Bool) (ad : SlideOracleV2.Admissible B) (unit : IsUnit U.det) (pos : 0<n) (inside : i+n ≤ d) :
    let C := C5.applyChange B U
    let A := C5.block C i n
    let r := SlideMove.subRun o A b
    let Z := combine U (embed i r.out)
    let w := SlideMove.widthArg B C A U
    let z := SlideTidy.costArg B Z
    movePrice o l B U i b + callerReserve d + 8*(w+2)^8 + 8*(z+2)^8 ≤ (C5.moveAt o B U i n b).work := by
  intro C A r Z w z
  have af : SlideOracleV2.Admissible A := SlideOracleV2.move_input B ad U unit pos inside false
  have child : chosenFee o l A b ≤ r.work := by
    cases b
    · exact SlidePlacedInstall.primalPaid o A l.child af
    · exact SlideDualMove.funded o A l.child af
  have ru : IsUnit r.out.det := by
    cases b
    · exact C5.primal_unit_all o A
    · exact C5.dualMove_unit_all o A
  have zu : IsUnit Z.det := C5.combine_unit unit (C5.embed_unit i inside r.out ru)
  have pre := prefixActual B U l i b ad unit (by omega)
  change SlideBudget.actual (SlideMove.project l B U i b) ≤ 8*(w+2)^8 at pre
  have post := (SlideBudget.paid_iff (SlideMove.finish o l B U i b) _).mp (SlideMove.finishPaidV2 o l B U i b ad.independent zu)
  have left : width (intMatrixRat U) ≤ w := by dsimp only [w,SlideMove.widthArg]; omega
  have combined : width (intMatrixRat Z) ≤ z := by dsimp only [z,SlideTidy.costArg]; omega
  have wb : width B ≤ w := by dsimp only [w,SlideMove.widthArg]; omega
  have capacity := widthRoom B ad
  have dm := ad.columns_le_rows
  have room : 3*d+6 ≤ w := by omega
  have emb := (embeddedFunded U (embed (d := d) i r.out) unit (left.trans (le_max_left w z))
    (combined.trans (le_max_right w z)) (room.trans (le_max_left w z))).1
  have cap := mergePowers (a := w) (b := z)
  have tidy := SlideTidy.fundedFrame B Z ad
  change _ ≤ 8*(z+2)^8 at tidy
  change SlideBudget.actual (SlideMove.finish o l B U i b) ≤ embedFee d (width (intMatrixRat U)+width (intMatrixRat (embed (d := d) i r.out)))+
    (tidyFrameFee B Z+0) at post
  have ctl := controller (d := d) (s := w) (by omega) (by omega)
  rw [moveBill,SlidePlacedInstall.tidyBill]
  change (134+SlideBudget.actual (SlideMove.project l B U i b)+(3+(3+(73+chosenFee o l A b+63)+0))+
    SlideBudget.actual (SlideMove.finish o l B U i b))+callerReserve d+8*(w+2)^8+8*(z+2)^8 ≤ 
      64*(w+2)^8+r.work+64*(z+2)^8
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
