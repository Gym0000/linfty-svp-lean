import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortOperandReplay

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open OperandReplay

set_option maxRecDepth 60000 in
replay_operand_rules shortCalledIn shortSuffixIn

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
