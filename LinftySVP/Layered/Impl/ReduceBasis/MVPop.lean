import LinftySVP.Layered.Impl.ReduceBasis.MVTable

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
open Algorithm Structured Kit C5 ArrayKernel MVTrace

def score : R := 144
def winner : R := 146
def index : R := 147
def take : Text := block (qmov score metric ++ [mov winner 151,mov index 148])
def pending : Text := seqs [op (.add 151 150 one),scoreCode target 151,coeffWidth 151 139,
  block [.add widthArg wb wt,.add widthArg widthArg 139],charge,
  .ifPos winner (qlt metric score take .skip) take]
def visit : Text := seqs [Slots.entry 150 148,block [.load 151 150,.sub flag 151 one],
  .ifPos flag pending (op (.add ledger ledger two))]
def body : Text := seqs [block (qset score 0 ++ [.const winner 0,.const index 0]),times 148 149 slots visit]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
