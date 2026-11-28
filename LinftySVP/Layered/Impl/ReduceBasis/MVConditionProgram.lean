import LinftySVP.Layered.Impl.ReduceBasis.MVConditionChild
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionInitial
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicReturn

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionProgram
open Algorithm Structured Kit ArrayKernel C5
open SlideWorkspace (get put set move addSlot offset)
open SlideCalls (matrix fee basisSize invoke)

def initOps : Ops := [.const 150 0,.add 3 168 150,.const 151 96,.add 151 3 151]
def startFrame : Text := seqs [block initOps,put SlideCalls.rows 160,put SlideCalls.rank 161,put SlideCalls.B 164,put SlideCalls.fuel 251,put SlideCalls.cursor 151,
  SlideCalls.enterNested,set SlideCalls.descriptor 0,set SlideCalls.data 0,set SlideCalls.count 0,set firstChunk 0,set lastChunk 0,set totalCount 0,
  set threeSlot 3,set fiveSlot 5,matrix SlideCalls.output SlideCalls.rank SlideCalls.rank]

def iteration (t : Text) : Text := seqs [openChunk,
  matrix 18 SlideCalls.rows SlideCalls.rank,matrix 19 SlideCalls.rows activeRank,matrix 20 SlideCalls.rows activeRank,
  matrix 22 activeRank activeRank,matrix 23 activeRank activeRank,matrix 24 SlideCalls.rows activeRank,
  matrix 25 activeRank activeRank,matrix 26 activeRank activeRank,matrix 27 SlideCalls.rank SlideCalls.rank,
  SlideMatrices.applyChange SlideCalls.rows SlideCalls.rank SlideCalls.B SlideCalls.output 18,SlideMatrices.blockMatrix SlideCalls.rows SlideCalls.rank 18 SlideCalls.zeroSlot activeRank 19,
  SlideMatrices.dual true SlideCalls.rows activeRank 19 20,
  fee [basisSize SlideCalls.rows SlideCalls.rank SlideCalls.B,basisSize SlideCalls.rows SlideCalls.rank 18,basisSize SlideCalls.rows activeRank 19,basisSize SlideCalls.rows activeRank 20,
    basisSize SlideCalls.rank SlideCalls.rank SlideCalls.output],
  halfRank,get activeRank 161,block Condition.routeOps,.ifPos 150 (longCall t) (shortCall t),closeChunk,
  invoke SlideProgram.install [(SlideCalls.rows,SlideCalls.rows),(SlideCalls.rank,activeRank),(SlideCalls.B,20),(SlideCalls.z,21),(SlideCalls.output,22)],
  SlideMatrices.returnDual activeRank 22 23,SlideMatrices.applyChange SlideCalls.rows activeRank 19 23 24,
  fee [basisSize SlideCalls.rows activeRank 24,basisSize activeRank activeRank 22,basisSize activeRank activeRank 23],
  SlideMatrices.lll SlideCalls.rows activeRank 24 25,SlideMatrices.combine activeRank 23 25 26,
  SlideMatrices.embedCombine SlideCalls.rank SlideCalls.output SlideCalls.zeroSlot activeRank 26 27,SlideMatrices.tidy SlideCalls.rows SlideCalls.rank SlideCalls.B 27 SlideCalls.output,
  SlideWorkspace.subNat activeRank activeRank SlideCalls.oneSlot,SlideWorkspace.subNat left left SlideCalls.oneSlot,get left 234]

def prefixCode (t : Text) : Text := seqs [startFrame,SlideMatrices.lll SlideCalls.rows SlideCalls.rank SlideCalls.B SlideCalls.output,
  move activeRank SlideCalls.rank,get SlideCalls.rank 152,get SlideCalls.fuel 153,op (.sub 154 152 153),
  .ifPos 154 (put left 153) (put left 152),get left 234,.whilePos 234 (iteration t),flatten]

def sumCtr : Counter := ⟨90,91,92,by decide,by decide,by decide⟩
def itemOps : Ops := [.const 150 5,.mul 150 251 150,.add 150 249 150,.const 151 4,
  .add 150 150 151,.load 150 150,.add 218 218 150]
def workCode : Text := .seq (block [.const 150 0,.add 218 216 150]) (sumCtr.code (block itemOps))

/-- Apply the same conditioner-selected U to the original B, then present C,
the live history, and the two ledgers to the common mapped-SVP tail. -/
def exactInputs : Text := seqs [matrix 18 SlideCalls.rows SlideCalls.rank,SlideMatrices.applyChange SlideCalls.rows SlideCalls.rank SlideCalls.B SlideCalls.output 18,
  SlideWorkspace.basisWidth SlideCalls.rows SlideCalls.rank SlideCalls.B 79,get 79 215,get SlideCalls.output 194,get directory 249,get totalCount 250,
  get SlideCalls.rows 160,get SlideCalls.rank 161,op (.add 162 161 161),get 18 164,get SlideCalls.cursor 168,get SlideCalls.localOps 216,get SlideCalls.peak 217,workCode]

def exactText (t : Text) : Text := .seq (block [.const 150 0,.add 251 161 150])
  (.seq (ConditionBank.code (.seq (prefixCode t) exactInputs)) Mapped.tail)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionProgram
