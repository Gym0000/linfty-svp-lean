import LinftySVP.Layered.Impl.ReduceBasis.MVRelax
import LinftySVP.Layered.Impl.ReduceBasis.MVCVP

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel MVTrace

def remaining : R := 196
def output : R := 198
def length : R := 199
def neighbors : Text := times 200 201 count (seqs [
  block [.mul Relax.v 200 rank,.add Relax.v facets Relax.v],Relax.body])
def extract : Text := seqs [copyZ current Pop.winner,
  block ([.sub addr Pop.winner one,.store addr one,mov Relax.u current] ++ qmov Relax.lo Pop.score),
  neighbors,op (dec remaining),.ifPos remaining .skip (op (inc ledger))]
def loop : Text := .ifPos remaining
  (.whilePos remaining (seqs [Pop.body,.ifPos Pop.winner extract (op (.const remaining 0))])) (op (inc ledger))

def addresses : Text := seqs [buffers,powerTwo rank slots,
  block [.add table trial rank,.add addr rank one,.mul addr slots addr,.add output table addr]]
def seedCurrent : Text := seqs [keyOf current 191,Slots.entry 192 191,
  block [.store 192 two,.add 190 192 one],copyZ 190 current]
def collect : Text := seqs [op (.const length 0),times 148 149 slots (seqs [
  Slots.entry 150 148,op (.load flag 150),.ifPos flag (seqs [
    block [.add 151 150 one,.mul 195 length rank,.add 195 output 195],copyZ 195 151,op (inc length)]) .skip])]
def fromCurrent : Text := seqs [Slots.clear,seedCurrent,
  block [.add aux slots slots,.add aux aux aux,.add aux aux rank,inc aux,.add ledger ledger aux,mov remaining slots],
  loop,collect]
def body : Text := seqs [addresses,CVP.body,fromCurrent]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
