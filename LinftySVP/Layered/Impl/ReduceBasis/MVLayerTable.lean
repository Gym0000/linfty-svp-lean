import LinftySVP.Layered.Impl.ReduceBasis.MVEnumerate
import LinftySVP.Layered.Impl.ReduceBasis.MVHeight

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel MVTrace
open ArrayAudit (Words)

def outerWidth : R := 206
def capacity : R := 207
def parentTable : R := 208
def index : R := 209
def remaining : R := 210
def childArena : R := 211
def point : R := 212
def joined : R := 213
def list : R := 214
def number : R := 215
def lower : R := 218
def finished : R := 220
def item : R := 221

def layout : Text := block [mov parentTable arena,.add addr rank one,.mul addr capacity addr,
  .add joined parentTable addr,.add point joined rank,.add addr rows rows,.add childArena point addr]
def selectOuter : Text := block [mov table parentTable,mov slots capacity,mov wb outerWidth,.const target 0]

/-- Every occupied slot pays for its width even after the Boolean accumulator
has become false. Absent slots only read their state words. -/
def doneItem : Text := seqs [Slots.entry 150 148,op (.load flag 150),
  .ifPos flag (seqs [op (.add 151 150 one),coeffWidth 151 139,op (.add widthArg wb 139),charge,
    scoreCode zero 151,qle metric lower .skip (op (.const finished 0))])
    (block [inc ledger,.const finished 0])]
def doneBody : Text := seqs [op (.const finished 1),times 148 149 slots doneItem]

/-- Snoc one coefficient, then compete at the resulting parity address.
The stored vector is copied before any later layer can reuse the input array. -/
def insertBody : Text := seqs [op (.sub 122 rank one),
  times 116 117 122 (seqs [getZ 118 item 116,setZ joined 116 118]),setZ joined 122 index,
  keyOf joined Relax.key,coeffWidth joined 140,block [.const Relax.oldWidth 0,.const Relax.improve 1],
  ifLT Relax.key slots (seqs [Slots.entry Relax.slot Relax.key,op (.load flag Relax.slot),
    .ifPos flag (seqs [op (.add Relax.old Relax.slot one),coeffWidth Relax.old Relax.oldWidth,
      scoreCode zero joined,block (qmov Relax.q metric),scoreCode zero Relax.old,
      qlt Relax.q metric .skip (op (.const Relax.improve 0))]) .skip])
    (op (.const Relax.improve 0)),
  block [.add widthArg wb 140,.add widthArg widthArg Relax.oldWidth],charge,
  .ifPos Relax.improve (seqs [block [.store Relax.slot one,.add Relax.old Relax.slot one],
    copyZ Relax.old joined]) .skip]

def scratch (a m d n : ℕ) := a+n*(d+1)+d+2*m
def top (a m d n : ℕ) :=
  let s := scratch a m d n
  max (Gram.limit s m d) (s+2*(d-1)+2*m+2^(d-1)*d+2^(d-1)*(d-1))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
