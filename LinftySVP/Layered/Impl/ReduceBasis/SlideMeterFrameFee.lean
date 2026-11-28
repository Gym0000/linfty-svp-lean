import LinftySVP.Layered.Impl.ReduceBasis.SlidePaidMatrixMeter
import LinftySVP.Layered.Impl.ReduceBasis.SlidePaidCoeffMeter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

theorem paidMatrixFrame {m d} (A : Mat m d) (fp ms ds ps os p : ℕ) (hf : 257<fp) (hp : 257<p) :
    PaidRule (SlideWorkspace.basisWidth ms ds ps os) (fieldWrites fp os)
      (params fp ms ds ps m d p++[basis p A]) [field fp os (C5.width A)] (3+(9+(1+(matrixFee m d (width A)+(3+0))))) := by
  apply startPaid
  slide_meter_step advancePaid (SlideStraightCost.paid setRegs (show SlideStraightCost.price MV.constants=some 3 from rfl))
  slide_meter_step advancePaid (SlideStraightCost.paid (loadBasic fp ms ds ps m d p hf) (show SlideStraightCost.price (SlideWorkspace.basic ms ds ps)=some 9 from rfl))
  slide_meter_step advancePaid (SlideStraightCost.paid (addReg 162 161 161 d d) (show SlideStraightCost.price (op (.add 162 161 161))=some 1 from rfl))
  have e : d+d=2*d := by omega
  rw [e]
  slide_meter_step advancePaid (paidMatrix A p hp)
  slide_meter_step advancePaid (SlideStraightCost.paid (store fp os (C5.width A) 152 (by decide)) (show SlideStraightCost.price (SlideWorkspace.put os 152)=some 3 from rfl))
  exact finishPaid (by slide_meter_reads)

theorem paidVectorFrame {d} (z : Coeff d) (fp ds ps os p : ℕ) (hf : 257<fp) (hp : 257<p) :
    PaidRule (SlideWorkspace.coeffWidth ds ps os) (fieldWrites fp os)
      [reg 3 fp,field fp ds d,field fp ps p,coeff p z] [field fp os (zwidth z)] (3+(3+(3+(vectorFee d (zwidth z)+(3+0))))) := by
  apply startPaid
  slide_meter_step advancePaid (SlideStraightCost.paid setRegs (show SlideStraightCost.price MV.constants=some 3 from rfl))
  slide_meter_step advancePaid (SlideStraightCost.paid (loadField fp ds d 161 hf) (show SlideStraightCost.price (SlideWorkspace.get ds 161)=some 3 from rfl))
  slide_meter_step advancePaid (SlideStraightCost.paid (loadField fp ps p 170 hf) (show SlideStraightCost.price (SlideWorkspace.get ps 170)=some 3 from rfl))
  slide_meter_step advancePaid (paidVector z p hp)
  slide_meter_step advancePaid (SlideStraightCost.paid (store fp os (zwidth z) 139 (by decide)) (show SlideStraightCost.price (SlideWorkspace.put os 139)=some 3 from rfl))
  exact finishPaid (by slide_meter_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
