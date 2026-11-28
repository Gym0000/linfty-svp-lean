import LinftySVP.Layered.Impl.ReduceBasis.SlideDualMoveChargesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideTourFeeBoundsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open SlidePrimal (Layout)
open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic
open private C5.rev_rank C5.primal_unit_all C5.return_unit_all C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide

theorem workBill {m d} (o : Oracle) (B : Mat m d) :
    let q := C5.primal o (reverseDual B)
    let V := returnDual q.out
    let C := C5.applyChange B V
    let t := C5.lll C
    (C5.dualMove o B).work = arithmeticFee (firstWidth B)+q.work+arithmeticFee (secondWidth C q.out V)+
      t.work+(C5.tidy B (combine V t.out)).work := by
  intro q V C t
  rw [model]
  simp only [Run.work,t,LLL.calls_nil,SlideHistory.tidy_calls,List.map_nil,List.sum_nil,Nat.add_zero]
  dsimp only [q,V,C]; omega

private theorem admin1 {m d s} (ms : m ≤ s) (ds : d ≤ s) (large : 6 ≤ s) :
    324+(33+200*(s+2)^3)+SlideLLL.wrapperFee m d ≤ 4*(s+2)^8 := by
  rw [SlideLLL.wrapper_eq]
  have md := Nat.mul_le_mul ms ds
  have dd := Nat.mul_le_mul ds ds
  have math (z : ℕ) (h : 6 ≤ z) : 324+(33+200*(z+2)^3)+(77+20*(z*z)+20*(z*z)) ≤ 4*(z+2)^8 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h; ring_nf; omega
  have pay := math s large
  omega

private theorem admin2 (s : ℕ) (large : 6 ≤ s) : 33+300*(s+2)^3 ≤ 4*(s+2)^8 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le large; ring_nf; omega

theorem funded {m d hist} (o : Oracle) (B : Mat m d) (l : Layout m d hist) (ad : SlideOracleV2.Admissible B) :
    fee o B l + SlideOracleV2.extra (reverseDual B) ≤ (C5.dualMove o B).work := by
  let D := reverseDual B
  let q := C5.primal o D
  let V := returnDual q.out
  let C := C5.applyChange B V
  let t := C5.lll C
  let Z := combine V t.out
  let a := firstWidth B
  let b := secondWidth C q.out V
  let c := SlideTidy.costArg B Z
  let firstM := 4+(((firstMeters l B).map Meter.timeBound).sum+29)
  let secondM := 4+(((secondMeters l C q.out V).map Meter.timeBound).sum+29)
  have u : IsUnit q.out.det := C5.primal_unit_all _ _
  have v : IsUnit V.det := C5.return_unit_all _ u
  have rankD : SlideOracleV2.Admissible D := ⟨ad.positive,ad.columns_le_rows,C5.rev_rank B ad.independent⟩
  have childPay := SlidePlacedInstall.primalPaid o D (child l) rankD
  change SlidePrimal.fee o D (child l)+SlideOracleV2.extra D ≤ q.work at childPay
  have firstVal : C5.width B ≤ a := by dsimp [a,firstWidth]; omega
  have retVal : C5.width (intMatrixRat q.out) ≤ b := by dsimp [b,secondWidth]; omega
  have valV : C5.width (intMatrixRat V) ≤ b := by dsimp [b,secondWidth]; omega
  have valZ : C5.width (intMatrixRat Z) ≤ c := by dsimp [c,SlideTidy.costArg]; omega
  have dims := SlideLLL.dimCharge B
  have bdim := SlideLLL.dimCharge (intMatrixRat V)
  have cc := widthRoom B ad
  have bb := widthRoom (intMatrixRat V) (SlideOracleV2.admissible_of_rank _ ad.positive
    (Matrix.linearIndependent_cols_of_det_ne_zero (C5.ArithmeticProof.cast_unit V v).ne_zero))
  have ma : m ≤ a := by omega
  have da : d ≤ a := by omega
  have lowA : 6 ≤ a := by omega
  have lowB : 3*d+6 ≤ b := by omega
  have rev : SlideBudget.actual (reverse l B) ≤ reverseFee B := by
    apply (SlideBudget.paid_iff (reverse l B) _).mp
    exact dualFramePaid B l.fp (work l) l.bp (Dpos l) 0 1 2 18 (by dual_layout l) (by dual_layout l)
      ⟨⟨by dual_layout l,Or.inl l.basisEnd⟩,by dual_layout l⟩ (by dual_buf l) ad.independent
      (by decide) (by decide) (by decide) (by decide)
  have r1 := (rev.trans (reverseFunded B ad)).trans
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right firstVal 2) 8))
  have r2 := (returnFunded q.out ad.positive u).trans
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right retVal 2) 8))
  have mix := productFromTwo (a := a) (b := b) ma da (Nat.add_le_add firstVal valV) lowA
  have comb := (embeddedFunded V t.out v (valV.trans (le_max_left b c))
    (valZ.trans (le_max_right b c)) (lowB.trans (le_max_left b c))).2
  have cap := mergePowers (a := b) (b := c)
  have tide := SlideTidy.fundedFrame B Z ad
  change tidyFrameFee B Z ≤ 8*(c+2)^8 at tide
  have m1 : firstM ≤ 33+2*(100*(a+2)^3) := meterBound (firstMeters l B) a 2
    (by simp [firstMeters,Meter.amount,a,firstWidth]) (by simp [firstMeters])
  have tr (T : Change d) : SlideWire.changeGrid T=(intMatrixRat T).transpose := rfl
  have m2 : secondM ≤ 33+3*(100*(b+2)^3) := meterBound (secondMeters l C q.out V) b 3 (by
    simp [secondMeters,Meter.amount,tr,LLL.transpose_width,b,secondWidth,Nat.add_assoc])
    (by simp [secondMeters])
  have h1 := admin1 ma da lowA
  have h2 := admin2 b (by omega)
  have last := (SlideBudget.paid_iff (finish o B l) _).mp (finishPaidV2 o B l ad)
  change SlideBudget.actual (finish o B l) ≤ returnFee q.out+(applyFee m d (C5.width B+C5.width (intMatrixRat V))+
    (secondM+(t.work+SlideLLL.wrapperFee m d+(combineFee d (C5.width (intMatrixRat V)+C5.width (intMatrixRat t.out))+
    (tidyFrameFee B Z+0))))) at last
  rw [workBill,SlidePlacedInstall.tidyBill]
  change 188+(SlideBudget.actual (reverse l B)+(firstM+0))+(73+SlidePrimal.fee o D (child l)+63)+
    SlideBudget.actual (finish o B l)+SlideOracleV2.extra D ≤ 64*(a+2)^8+q.work+64*(b+2)^8+t.work+64*(c+2)^8
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
