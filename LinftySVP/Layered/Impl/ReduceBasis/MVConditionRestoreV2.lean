import LinftySVP.Layered.Impl.ReduceBasis.MVConditionBankStepV2
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionProgram
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionShortRenamedV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionBank
open Algorithm Structured Kit ArrayKernel C5

def restoreHead : Ops := [.const 150 7,.sub 151 3 150,.load 3 151]
def restoreParts : List Text := [block restoreHead,ConditionProgram.peek 1 4,ConditionProgram.peek 2 5,
  ConditionProgram.peek 3 6,ConditionProgram.peek 4 7,ConditionProgram.peek 5 8,ConditionProgram.peek 6 9]

theorem receive_restore_parts :
    ConditionProgram.receiveChild = seqs ([SlideWorkspace.get 12 216,SlideWorkspace.get 13 217,
      SlideWorkspace.get 10 230,SlideWorkspace.get 16 232]++restoreParts++
      [SlideWorkspace.put 21 230,SlideWorkspace.put ConditionProgram.chunkCount 232,
       SlideWorkspace.collect SlideCalls.localOps SlideCalls.peak,SlideWorkspace.move ConditionProgram.directory ConditionProgram.childDesc,
       SlideWorkspace.move SlideCalls.cursor ConditionProgram.childWork]) := rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionBank
