import LinftySVP.Layered.Impl.ReduceBasis.SlidePrimalFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideDualFrameFeesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLNumericalV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open SlidePrimal (Layout)
open private C5.primal_unit_all C5.return_unit_all C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide

def lastFee {m d hist} (o : Oracle) (B : Mat m d) (l : Layout m d hist) :=
  let q := C5.primal o (reverseDual B)
  let V := returnDual q.out
  let C := C5.applyChange B V
  let t := C5.lll C
  let Z := combine V t.out
  let meter := 4+(((secondMeters l C q.out V).map Meter.timeBound).sum+29)
  returnFee q.out+(applyFee m d (width B+width (intMatrixRat V))+(meter+
    (t.work+SlideLLL.wrapperFee m d+(combineFee d (width (intMatrixRat V)+width (intMatrixRat t.out))+
    (tidyFrameFee B Z+0)))))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· dsimp only [p] at *; dual_last_reads l); (· intro i hi; dsimp only [p] at *; dual_last_bounds l)))
set_option maxHeartbeats 1350000 in
theorem finishPaidV2 {m d hist} (o : Oracle) (B : Mat m d) (l : Layout m d hist) (ad : SlideOracleV2.Admissible B) :
    PaidRule (seqs lastTexts) (lastArea l) (after o B l) (exitWords l (C5.dualMove o B)) (lastFee o B l) := by
  let q := C5.primal o (reverseDual B)
  let V := returnDual q.out
  let C := C5.applyChange B V
  let w := secondWidth C q.out V
  let t := C5.lll C
  let Z := combine V t.out
  let paid₁ := arithmeticFee (firstWidth B)+q.localOps
  let pk := max (firstWidth B) q.peak
  have high : 257<l.fp := by dual_layout l
  have endF : l.fp+96 ≤ work l := by dual_layout l
  let p := work l
  have bbuf : Buffer l.fp p l.bp (2*(m*d)) := ⟨⟨by dual_layout l,Or.inl l.basisEnd⟩,by dsimp [p]; dual_layout l⟩
  have dbuf : Buffer l.fp p l.dst (2*(d*d)) := ⟨⟨by dual_layout l,Or.inl l.resultEnd⟩,by dsimp [p]; dual_layout l⟩
  have ubuf : Buffer l.fp p (Upos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  have vbuf : Buffer l.fp p (Vpos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  have cbuf : Buffer l.fp p (Cpos l) (2*(m*d)) := by dsimp [p]; dual_buf l
  have wbuf : Buffer l.fp p (Wpos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  have zbuf : Buffer l.fp p (UVpos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  obtain ⟨bc,cu,uu⟩ := numericalRoom p d d
  have ratio : SizePass.limit p d d=LLL.uBase p d d := rfl
  have un : IsUnit q.out.det := C5.primal_unit_all _ _
  have vn : IsUnit V.det := C5.return_unit_all _ un
  have zu : IsUnit Z.det := C5.combine_unit vn (C5.lll_unit _)
  have rank : FullColRank C := fullColRank_mul_intMatrix _ ad.independent V vn
  rw [model]; unfold exitWords
  apply startPaid
  apply advancePaid (returnDualFramePaid q.out l.fp p (Upos l) (Vpos l) 1 19 20 high endF ubuf vbuf un (by decide) (by decide) (by decide))
  · dual_last_reads l
  · intro i hi; dsimp only [p] at *; dual_last_bounds l
  stp advancePaid (paidApplyFrame (product l) 0 1 2 20 21 (by decide) (by decide) (by decide) (by decide) (by decide) B V)
  stp advancePaid (chargeSecond l C q.out V paid₁ pk)
  have lll := SlideLLL.frame C l.fp p (Cpos l) (Wpos l) 0 1 21 22 (paid₁+arithmeticFee w) (max pk w)
    high endF cbuf wbuf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  stp advancePaid (lll.widen (fun _ h => h) (fun _ h => h) (Nat.add_le_add_right (SlideLLL.settled _ C (SlideLLL.numerical _ C rank)) _))
  stp advancePaid (paidCombineFrame V t.out l.fp p (Vpos l) (Wpos l) (UVpos l) 1 20 22 23 high endF vbuf wbuf zbuf
    (by decide) (by decide) (by decide) (by decide))
  stp advancePaid (tidyFramePaid B Z ad.independent zu l.fp p l.bp (UVpos l) l.dst 0 1 2 23 10 (paid₁+arithmeticFee w+t.localOps) (max (max pk w) t.peak)
    high endF bbuf zbuf dbuf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact finishPaid (by dsimp only [p] at *; dual_last_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
