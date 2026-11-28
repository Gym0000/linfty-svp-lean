import LinftySVP.Layered.Impl.ReduceBasis.MVFace

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel MVTrace

def scale : R := 174
def fuel : R := 175
def originalT : R := 176
def remaining : R := 177
def savedWidth : R := 180
def again : Text := seqs [subScaled current Face.winner scale,op (dec remaining),
  .ifPos remaining .skip (op (inc ledger))]
def iteration : Text := seqs [
  residualTo residual originalT current,op (mov target residual),pointWidth target wt,Face.body,
  coeffWidth current 140,coeffWidth Face.winner 141,bitLength scale 142,
  block [.add widthArg wb wt,.add widthArg widthArg 140,.add widthArg widthArg 141,
    .add widthArg widthArg 142],charge,block [mov 142 scale,.const 143 1],
  qlt 142 Face.ratio again (op (.const remaining 0))]
def body : Text := seqs [block [mov originalT target,mov savedWidth wt,mov remaining fuel],
  .ifPos remaining (.whilePos remaining iteration) (op (inc ledger)),
  block [mov target originalT,mov wt savedWidth]]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
