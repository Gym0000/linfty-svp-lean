import LinftySVP.Layered.Impl.ReduceBasis.MVCode

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit

/-- Each key is a canonical score pair followed by a pointer to an immutable
signed vector. Two dense buffers swap roles after a complete merge pass. -/
def src : R := 204
def dst : R := 205
def n : R := 206
def span : R := 211
def first : R := 212
def middle : R := 213
def finish : R := 214
def left : R := 215
def right : R := 218
def cursor : R := 219
def countLeft : R := 220
def lp : R := 221
def rp : R := 222
def wp : R := 223
def merging : R := 224
def passing : R := 225

def record (out base i : R) : Text := block [.add addr i i,.add addr addr i,.add out base addr]
def transfer (ptr cursor : R) : Text := block (qread 94 ptr ++ qwrite wp 94 ++ [
  .add addr ptr two,.load 96 addr,.add addr wp two,.store addr 96,inc cursor])
def copyL : Text := .seq (record lp src left) (transfer lp left)
def copyR : Text := .seq (record rp src right) (transfer rp right)
def compete : Text := seqs [record lp src left,record rp src right,block (qread 94 lp ++ qread 96 rp),
  qle 94 96 (transfer lp left) (transfer rp right)]
def mergeOne : Text := seqs [record wp dst cursor,
  ifLT left middle (ifLT right finish compete copyL) copyR,block [inc cursor,dec countLeft]]
def pair : Text := seqs [op (.add middle first span),ifLT n middle (op (mov middle n)) .skip,
  op (.add finish middle span),ifLT n finish (op (mov finish n)) .skip,
  block [mov left first,mov right middle,mov cursor first,.sub countLeft finish first],
  .whilePos countLeft mergeOne,block [mov first finish,.sub merging n first]]
def pass : Text := seqs [block [.const first 0,mov merging n],.whilePos merging pair,
  block [mov 226 src,mov src dst,mov dst 226,.add span span span,.sub passing n span]]
def code : Text := seqs [block [.const span 1,.sub passing n span],.whilePos passing pass]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
