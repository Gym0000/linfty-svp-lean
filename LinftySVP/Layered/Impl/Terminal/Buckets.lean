import LinftySVP.Layered.Impl.Terminal.Index
import LinftySVP.Layered.Impl.Terminal.Heavy

/-! Construct a binary dominance table for one paid heavy group. The leaf
bucket entries contain right-side occurrence IDs in stable order. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Machine
open Algorithm Structured Kit

/-- Read the combined ID at a sorted-record index. Register 235 is temporary. -/
def idAt (d records index : Reg) : Ops :=
  [.mul 235 index two,.add 235 records 235,.add 235 235 one,.load d 235]

def keyAt (d records index : Reg) : Ops :=
  [.mul 235 index two,.add 235 records 235,.load d 235]

private def histogram : Text := seqs [
  block (loadSlot 140 Slot.pitch ++ loadSlot 141 Slot.counts ++ [mov 142 141,mov 143 140]),
  counted 143 (block [.store 142 zero,.add 142 142 one]),
  block (loadSlot 144 Slot.leftEnd ++ loadSlot 145 Slot.groupEnd ++ loadSlot 146 Slot.records ++
    loadSlot 147 Slot.masks ++ [.sub 143 145 144]),
  counted 143 (block (idAt 148 146 144 ++ [.add 149 147 148,.load 149 149,.add 149 141 149,
    .load 150 149,.add 150 150 one,.store 149 150,.add 144 144 one]))]

private def stableIds : Text := seqs [
  block (loadSlot 151 Slot.offsets ++ [mov 142 141,mov 152 151,mov 143 140,.const 153 0]),
  counted 143 (block [.load 154 142,.add 153 153 154,.store 152 153,.add 142 142 one,.add 152 152 one]),
  block (loadSlot 144 Slot.leftEnd ++ loadSlot 155 Slot.leftCount ++ loadSlot 156 Slot.ids ++
    [.sub 143 145 144,mov 144 145]),
  counted 143 (block ([.sub 144 144 one] ++ idAt 148 146 144 ++ [.add 149 147 148,.load 149 149,
    .add 149 151 149,.load 150 149,.sub 150 150 one,.store 149 150,.add 150 156 150,
    .sub 148 148 155,.store 150 148]))]

private def leaves : Text := seqs [
  block (loadSlot 157 Slot.links ++ [mov 158 157,mov 152 151,mov 143 140]),
  counted 143 (block [.load 159 152,.add 159 156 159,.store 158 159,.add 152 152 one,.add 158 158 three])]

/-- For index j, low=j%stride and prefix=j/(2*stride)*(2*stride).
The first child count uses prefix+low in the previous count layer. -/
private def layerCell : Text := seqs [
  block [.emod 168 165 162,.ediv 169 165 163,.mul 169 169 163,.add 169 169 168,
    .add 170 141 169,.load 170 170,.store 167 170,.mul 171 169 three,.add 171 157 171,
    .add 167 167 one,.store 167 171,.mul 172 162 three,.add 171 171 172,.add 167 167 one,
    .store 167 171,.add 167 167 one,.add 173 141 165,.load 170 173,.ediv 174 165 162,.emod 174 174 two],
  .ifPos 174 (block [.sub 173 173 162,.load 173 173,.add 170 170 173]) .skip,
  block [.store 166 170,.add 166 166 one,.add 165 165 one]]

private def nextLayer : Text := seqs [
  block [.mul 163 162 two,.const 165 0,.add 166 141 140,.mul 167 140 three,.add 167 157 167,mov 164 140],
  counted 164 layerCell,
  block [.add 141 141 140,.mul 167 140 three,.add 157 157 167,mov 162 163]]

def buildBuckets : Text := seqs [histogram,stableIds,leaves,
  block (loadSlot 161 Slot.dim ++ [.const 162 1]),counted 161 nextLayer]

/-- A size s>0 belongs to a light run precisely at (s-1)^2 < 2^n.
The test includes equality with the frozen ceil-sqrt threshold. -/
theorem light_iff (n s : ℕ) (pos : 0 < s) :
    s ≤ Search.Terminal.threshold n ↔ (s-1)*(s-1) < 2^n := by
  constructor
  · intro h
    by_contra! bad
    have below := Search.Terminal.ceilSqrt_minimal (2^n) (s-1) bad
    change s ≤ Search.Terminal.ceilSqrt (2^n) at h
    omega
  · intro h
    by_contra! exceeds
    have le : Search.Terminal.threshold n ≤ s-1 := by omega
    have sq := Nat.mul_self_le_mul_self le
    have lim := Search.Terminal.threshold_square n
    omega

end LinftySVP.Layered.Main.Impl.Terminal.Machine
