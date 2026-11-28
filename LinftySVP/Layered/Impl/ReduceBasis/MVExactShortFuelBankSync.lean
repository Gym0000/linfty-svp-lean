import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelBankTrace
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBank
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBasic
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionBankStepV2
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionProgram
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Any
import LinftySVP.Layered.Impl.ReduceBasis.KernDual
import LinftySVP.Layered.Impl.ReduceBasis.KernDualTidy

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel ConditionBank ReturningHorizonBounds

/-- Conditions needed to compare the two executions when both already have
window certificates. Only effective addresses of indirect operations matter. -/
def indirect (u : Memory) : Instr → Prop
  | .load _ r | .store r _ => number (u r).toNat=(u r).toNat
  | .randBit _ | .halt => False
  | _ => True

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
