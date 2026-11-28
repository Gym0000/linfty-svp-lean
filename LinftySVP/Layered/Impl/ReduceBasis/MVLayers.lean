import LinftySVP.Layered.Impl.ReduceBasis.MVLayerTable

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel MVTrace

def targetPoint : Text := seqs [block [.sub 123 rank one,mov 112 index,.const 113 1],
  times 116 117 rows (seqs [basisCell 94 116 123,qbin .mul 104 112 94,setQ point 116 104])]
def insertList : Text := times 228 229 number (seqs [
  block [.sub aux rank one,.mul item 228 aux,.add item list item],insertBody])
def next : Text := seqs [targetPoint,block [dec rank,mov target point,mov arena childArena],
  dimensions,Enum.body,block [mov list Enum.output,mov number Enum.length,inc rank],
  selectOuter,insertList,block [inc index,dec remaining],
  .ifPos remaining .skip (op (inc ledger))]
def iteration : Text := seqs [
  block [.mul 112 index index,.const 113 1],qbin .mul lower 112 Height.square,
  doneBody,.ifPos finished (op (.const remaining 0)) next]
def loop : Text := .ifPos remaining (.whilePos remaining iteration) (op (inc ledger))

/-- The old layer table is kept below the child scratch even while Gram.code
is computing the height. The active prefix is explicitly copied using stride. -/
def prepare : Text := seqs [layout,basisWidth,block [mov outerWidth wb,mov arena childArena],
  Height.code,selectOuter]

def representatives : Text := seqs [powerTwo rank capacity,prepare,Slots.clear,
  block [.add aux capacity capacity,.add aux aux aux,.add ledger ledger aux,mov widthArg outerWidth],
  charge,block [mov remaining Height.fuel,.const index 0],loop,
  op (mov Enum.output childArena),Enum.collect]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
