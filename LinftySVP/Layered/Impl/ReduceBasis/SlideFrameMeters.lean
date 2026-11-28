import LinftySVP.Layered.Impl.ReduceBasis.SlideMatrixMeter
import LinftySVP.Layered.Impl.ReduceBasis.SlideCoeffMeter
import LinftySVP.Layered.Impl.ReduceBasis.SlideChargeMeter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps



theorem frameCharge (fp n old pk : ℕ) (hf : 257<fp) :
    Rule (SlideWorkspace.charge 50 12 13) (ledgerWrites fp)
      [reg 3 fp,field fp 50 n,field fp 12 old,field fp 13 pk]
      [field fp 12 (old+arithmeticFee n),field fp 13 (max pk n)] := by
  apply beginRule
  slide_meter_step advance setRegs
  slide_meter_step advance (loadField fp 50 n 154 hf)
  slide_meter_step advance (loadField fp 12 old 216 hf)
  slide_meter_step advance (loadField fp 13 pk 217 hf)
  slide_meter_step advance (chargeMeter n old pk)
  slide_meter_step advance (store fp 12 (old+arithmeticFee n) 216 (by decide))
  slide_meter_step advance (store fp 13 (max pk n) 217 (by decide))
  exact finishRule (by slide_meter_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
