import LinftySVP.Layered.Impl.ReduceBasis.MVLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Slots
open Algorithm Structured Kit C5 ArrayKernel MVTrace
open ArrayAudit (Words)

def entry (dst i : R) : Text := block [.add addr rank one,.mul addr i addr,.add dst table addr]
def clear : Text := times 148 149 slots (seqs [entry 150 148,op (.store 150 zero)])

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Slots
