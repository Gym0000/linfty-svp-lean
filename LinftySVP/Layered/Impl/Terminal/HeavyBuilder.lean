import LinftySVP.Layered.Impl.Terminal.BucketFill
import LinftySVP.Layered.Impl.Terminal.Histogram
import LinftySVP.Layered.Impl.Terminal.Resources

/-! Bind each stable-bucket proof to its exact occurrence in the frozen
terminalReport arm. Counter words use the same histogram as the rank lookup. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
open Algorithm Structured Model Kit Machine Search Search.Terminal Moments
open private Machine.nextLayer from LinftySVP.Layered.Impl.Terminal.Buckets

def zeroHeader : Ops := loadSlot 140 Slot.pitch ++ loadSlot 141 Slot.counts ++ [mov 142 141,mov 143 140]
def countHeader : Ops := loadSlot 144 Slot.leftEnd ++ loadSlot 145 Slot.groupEnd ++ loadSlot 146 Slot.records ++
  loadSlot 147 Slot.masks ++ [.sub 143 145 144]
def endHeader : Ops := loadSlot 151 Slot.offsets ++ [mov 142 141,mov 152 151,mov 143 140,.const 153 0]
def scatterHeader : Ops := loadSlot 144 Slot.leftEnd ++ loadSlot 155 Slot.leftCount ++ loadSlot 156 Slot.ids ++
  [.sub 143 145 144,mov 144 145]
def leafHeader : Ops := loadSlot 157 Slot.links ++ [mov 158 157,mov 152 151,mov 143 140]
def layerHeader : Ops := loadSlot 161 Slot.dim ++ [.const 162 1]

def counting : Text := seqs [
  block zeroHeader,counted 143 (block Stable.Fill.Kind.zeros.ops),
  block countHeader,counted 143 (block Stable.Histogram.ops)]
def scatter : Text := seqs [
  block endHeader,counted 143 (block Stable.Ends.ops),
  block scatterHeader,counted 143 (block Stable.scatterOps)]
def leafPointers : Text := seqs [block leafHeader,counted 143 (block Stable.Fill.Kind.links.ops)]

theorem buildBuckets_text : Machine.buildBuckets =
    seqs [counting,scatter,leafPointers,block layerHeader,counted 161 Machine.nextLayer] := rfl

/-- The six fixed prologues and the certified loop ceilings, counted once
per heavy group. Group dispatch and scanning have their own remaining credit. -/
def stageSteps (n right : ℕ) :=
  let p := 2^n
  zeroHeader.length+(6*p+3)+countHeader.length+(15*right+3)+endHeader.length+(9*p+3)+
    scatterHeader.length+(18*right+3)+leafHeader.length+(9*p+3)+layerHeader.length+((31*p+17)*n+3)

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
