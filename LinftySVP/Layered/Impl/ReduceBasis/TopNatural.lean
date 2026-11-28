import LinftySVP.Layered.Impl.ReduceBasis.TopDirect
import LinftySVP.Layered.Impl.ReduceBasis.TopFinish
import LinftySVP.Layered.Impl.ReduceBasis.SlideAskFields

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Rule reg field scalar fieldWrites loadField store)


theorem blockLengthField (d : ℕ) : Rule (Layered.block blockLengthOps) {141,142}
    [reg 140 d] [reg 141 (blockLength d)] := by
  apply Fragment.uniformBlock (det := by simp [blockLengthOps,Named.Op.lower])
  · intro u v h g; simp [SlideMemory.Known,reg] at h g
    simp [blockLengthOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,
      Finsupp.update_apply,h,g]
  · intro u h; simp [SlideMemory.Known,reg] at h ⊢
    refine ⟨evalBlock_frame (by simp [blockLengthOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [blockLengthOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h,blockLength_eq,
      Int.natCast_ediv,two_mul]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
