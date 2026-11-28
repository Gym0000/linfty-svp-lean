import LinftySVP.Layered.Impl.ReduceBasis.SlideDualArrayFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideChangeFrameFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideDualCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic

theorem dualRegsPaid {m d} (B : Mat m d) (rev num : Bool) (p : ℕ) (hp : 257<p) (rank : FullColRank B) :
    PaidRule (SlideDual.code rev num) (SizePass.owned p m d)
      [reg 160 m,reg 161 d,reg 164 p,basis p B]
      [reg 173 (SizePass.baseR p m d),basis (SizePass.baseR p m d) (SlideDual.resultMatrix B rev num)] (SlideDual.arrayFee B) := by
  apply (SlideBudget.paid_iff (dualRegs B rev num p hp) _).mpr
  apply (SlideBudget.actual_le_iff (dualRegs B rev num p hp) _).mpr
  intro u src w v j st
  obtain ⟨path,bd⟩ := SlideDual.arrayPaid hp B rev num rank (fun _ => none)
  obtain ⟨r,c,ptr,data,_⟩ := src
  have entry := SlideArray.dual hp B u ((scalar_holds ..).mp r) ((scalar_holds ..).mp c) ((scalar_holds ..).mp ptr)
    (SlideWire.toPairs _ _ _ data)
  obtain ⟨_,k,go,cost,_,_⟩ := path.run path.budget.window u path.budget.fits_window entry
  exact (SlideFuel.count_unique st go).le.trans (cost.trans bd)

def reverseFee {m d} (B : Mat m d) := SlideFrameCopy.copyFee (2*(m*d))+
  (9+(SlideDual.arrayFee B+(3+(SlideFrameCopy.copyFee (2*(m*d))+0))))
def returnFee {d} (U : Change d) := SlideTransfer.frameFee false d d+
  (9+(SlideDual.arrayFee (intMatrixRat U)+(3+(SlideTransfer.frameFee false d d+0))))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· dual_frame_reads); (· intro j hi; dual_frame_bounds)))
theorem dualFramePaid {m d} (B : Mat m d) (fp p bp dst ms ds bs os : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (src : Buffer fp p bp (2*(m*d))) (out : Buffer fp p dst (2*(m*d))) (rank : FullColRank B)
    (hm : ms<42) (hd : ds<42) (hb : bs<42) (ho : os<42) :
    PaidRule (SlideMatrices.dual true ms ds bs os) (dualArea fp p dst m d)
      [reg 3 fp,field fp ms m,field fp ds d,field fp bs bp,field fp os dst,field fp 11 p,basis bp B]
      [basis dst (reverseDual B)] (reverseFee B) := by
  obtain ⟨⟨bh,bf⟩,be⟩ := src
  obtain ⟨⟨dh,df⟩,de⟩ := out
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  have h := numericalRoom p m d
  have bound : SizePass.baseR p m d+2*(m*d)=SizePass.limit p m d := rfl
  apply startPaid
  stp advancePaid (paidCopyPlane B fp ms ds bs 11 bp p hf bh (by omega) (by omega) (by omega) (by decide) (Or.inr be))
  stp advancePaid (SlideStraightCost.paid (basicRegs fp ms ds 11 m d p hf) (ok := rfl))
  have kernel := dualRegsPaid B true false p (by omega) rank
  rw [SlideDual.reverse_eq] at kernel
  stp advancePaid kernel
  stp advancePaid (SlideStraightCost.paid (store fp 42 (SizePass.baseR p m d) 173 (by decide)) (ok := rfl))
  stp advancePaid (paidCopyPlane (reverseDual B) fp ms ds 42 os (SizePass.baseR p m d) dst hf (by omega) dh
    (by omega) (by decide) (by omega) (Or.inl (by omega)))
  exact finishPaid (by slide_read_sources)

theorem returnDualFramePaid {d} (U : Change d) (fp p up dst ds us os : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (src : Buffer fp p up (2*(d*d))) (out : Buffer fp p dst (2*(d*d))) (unit : IsUnit U.det)
    (hd : ds<42) (hu : us<42) (ho : os<42) :
    PaidRule (SlideMatrices.returnDual ds us os) (dualArea fp p dst d d)
      [reg 3 fp,field fp ds d,field fp us up,field fp os dst,field fp 11 p,change up U] [change dst (returnDual U)] (returnFee U) := by
  obtain ⟨⟨uh,uf⟩,ue⟩ := src
  obtain ⟨⟨dh,df⟩,de⟩ := out
  have h := numericalRoom p d d
  have bound : SizePass.baseR p d d+2*(d*d)=SizePass.limit p d d := rfl
  have first := paidTransferSquare (SlideWire.changeGrid U) fp up p ds us 11 hf uh (by omega) (Or.inl ue)
  change PaidRule _ _ _ [basis p (intMatrixRat U)] _ at first
  apply startPaid
  stp advancePaid first
  stp advancePaid (SlideStraightCost.paid (basicRegs fp ds ds 11 d d p hf) (ok := rfl))
  have kernel := dualRegsPaid (intMatrixRat U) true true p (by omega) (Matrix.linearIndependent_cols_of_det_ne_zero (C5.ArithmeticProof.cast_unit U unit).ne_zero)
  rw [SlideDual.return_eq] at kernel
  stp advancePaid kernel
  stp advancePaid (SlideStraightCost.paid (store fp 42 (SizePass.baseR p d d) 173 (by decide)) (ok := rfl))
  stp advancePaid (paidTransferSquare (intMatrixRat (returnDual U)) fp (SizePass.baseR p d d) dst ds 42 os hf (by omega) dh
    (Or.inr (by omega)))
  exact finishPaid (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
