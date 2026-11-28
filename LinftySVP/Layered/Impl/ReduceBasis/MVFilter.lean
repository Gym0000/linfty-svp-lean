import LinftySVP.Layered.Impl.ReduceBasis.MVStableSort
import LinftySVP.Layered.Impl.ReduceBasis.MVLayers

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel MVTrace

def signed : R := 202
def diff : R := 203
def bitsMax : R := 207
def past : R := 208
def accepted : R := 209
def number : R := 210
def vec : R := 136
def member : R := 137
def widthZ : R := 138
def keep : R := 139
def key : R := 144

def buffers : Text := block [mov signed arena,.add Sort.n count count,.mul addr Sort.n rank,
  .add diff signed addr,.add Sort.src diff rank,.add aux Sort.n Sort.n,.add aux aux Sort.n,
  .add Sort.dst Sort.src aux,.add past Sort.dst aux,.add past past addr,mov accepted past,
  .const number 0,.const bitsMax 1]
def makeKey (negative : Bool) : Text := seqs [
  block [.mul aux 227 rank,.add vec signed aux,.mul aux 228 rank,.add member facets aux],
  (if negative then times 116 117 rank (seqs [getZ 118 member 116,op (.sub 118 zero 118),setZ vec 116 118])
   else copyZ vec member),
  coeffWidth vec widthZ,op (.add widthArg wb widthZ),charge,scoreCode zero vec,
  Sort.record 221 Sort.src 227,block (qwrite 221 metric ++ [.add addr 221 two,.store addr vec]),
  bitLength metric 140,bitLength (metric+1) 141,op (.add 140 140 141),
  ifLT bitsMax 140 (op (mov bitsMax 140)) .skip,op (inc 227)]
def makeKeys : Text := seqs [op (.const 227 0),times 228 229 count (.seq (makeKey false) (makeKey true))]
def sortCharge : Text := seqs [bitLength Sort.n 140,
  block [inc 140,.add 141 Sort.n one,.mul 140 140 141,.add 142 bitsMax rank,
    .add 142 142 two,.mul 142 142 142,.mul 142 142 142,.mul 142 142 142,.const 143 64,
    .mul 142 142 143,.mul 140 140 142,.add ledger ledger 140]]
def testMember : Text := seqs [block [.mul aux 211 rank,.add member accepted aux],
  times 116 117 rank (seqs [getZ 118 member 116,getZ 119 vec 116,
    block [.add 118 118 118,.sub 118 118 119],setZ diff 116 118]),
  scoreCode zero diff,coeffWidth member 140,block [.add widthArg wb widthZ,.add widthArg widthArg 140],
  charge,qlt key metric .skip (op (.const keep 0))]
def testKey : Text := seqs [Sort.record 221 Sort.src 228,
  block (qread key 221 ++ [.add addr 221 two,.load vec addr]),
  .ifPos key (seqs [coeffWidth vec widthZ,op (.const keep 1),times 211 212 number testMember,
    .ifPos keep (seqs [op (.sub accepted accepted rank),copyZ accepted vec,op (inc number)]) .skip]) .skip]
def body : Text := seqs [buffers,makeKeys,sortCharge,Sort.code,times 228 229 Sort.n testKey,
  block [mov Enum.output accepted,mov Enum.length number]]
def footprint (d count : ℕ) := 4*count*d+d+12*count

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
