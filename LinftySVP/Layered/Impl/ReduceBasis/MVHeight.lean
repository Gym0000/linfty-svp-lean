import LinftySVP.Layered.Impl.ReduceBasis.MVCode
import LinftySVP.Layered.Impl.ReduceBasis.GramContract

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit

def square : R := 202
def sumSq : R := 204
def fuel : R := 230

/-- Preserve the parent's strided matrix and facet descriptors while materializing
the active prefix into the published dense Gram ABI. Rank is positive here. -/
def save : Text := block [mov 222 basis,mov 223 stride,mov 224 facets,mov 225 count,
  mov 226 arena,mov 227 target,mov 89 arena]
def copyBasis : Text := times 100 101 rows (times 92 93 rank (seqs [
  basisCell 94 100 92,block (qwrite 89 94 ++ [.add 89 89 two])]))
def headers : Text := block [mov basis arena,.add stride rank rank,.const 163 0,.mul aux rows stride,
  .add 165 basis aux,.add 166 165 aux,.add 167 166 stride,.add aux rows rows,.add 168 167 aux,
  .add 169 168 two,.const 170 2]
def restore : Text := block [mov basis 222,mov stride 223,mov facets 224,mov count 225,
  mov arena 226,mov target 227]

/-- Integer bisection maintains lo² ≤ x < hi² until the endpoints are adjacent. -/
def isqrt (x dst : R) : Text := seqs [block [.const 53 0,.add 54 x one,mov 55 x],
  .whilePos 55 (seqs [block [.add 56 53 54,.ediv 56 56 two,.mul 57 56 56],
    ifLE 57 x (op (mov 53 56)) (op (mov 54 56)),
    block [.sub 55 54 53,dec 55]]),op (mov dst 53)]
def code : Text := seqs [save,copyBasis,headers,Gram.code,constants,
  block (qset sumSq 0),times 116 117 rank (seqs [getQ square 166 116,qbin .add sumSq sumSq square]),
  restore,qbin .div 112 sumSq square,
  block [.sub 114 zero 112,.ediv 114 114 113,.sub 114 zero 114],
  isqrt 114 fuel,block [inc fuel,inc fuel,inc fuel]]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
