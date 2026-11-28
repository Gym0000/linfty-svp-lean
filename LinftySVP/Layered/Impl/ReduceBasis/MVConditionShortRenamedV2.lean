import LinftySVP.Layered.Impl.ReduceBasis.MVConditionBankStepV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideOraclePortsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionBank
open Algorithm Structured Kit C5 ArrayKernel
open ArrayAudit (Words facts)

theorem Aligned.high_word {u v : Memory} (al : Aligned u v) {j : ℕ} (hi : 24 < j) : v j=u j := by
  simpa only [high hi] using al j

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionBank
