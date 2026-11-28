import LinftySVP.Layered.Impl.Terminal.FirstPrices

/-! Reach the first charged query from the original nonempty packet and a
dirty bank. The continuation starts at the exact layout instruction, with
the original packet and all four computed spill cells on that same run. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
open Algorithm Structured Model Kit

def getDim : Ops := [.add 81 0 Machine.one,.load 40 81]
def finalQueryOps : Ops := Machine.loadSlot 7 Machine.Slot.child ++ Machine.loadSlot 9 Machine.Slot.remaining ++
  Machine.loadSlot 10 Machine.Slot.total ++ Machine.loadSlot 45 Machine.Slot.fee ++ [.add 10 10 Machine.one,.mul 10 10 45]
def queryRemainder : Text := Machine.seqs [Machine.layout,Machine.initTemplate,block finalQueryOps]

private def openWrites : Finset ℕ := {120,240,241,242,243,244}
private theorem opened {w : Window} {m : Memory} {len active : ℕ}
    (base : m 0=w.ptr) (header : m w.ptr=(len : ℤ)) (flag : m 4=active)
    (pos : 1 < active) (bound : active ≤ w.hi) (room : w.ptr+len+1 ≤ w.hi) :
    let u := evalBlock Query.openOps m
    Steps w (block Query.openOps) m u 8 ∧ SameOutside openWrites m u ∧
      Restored (w.ptr+len+1) u ∧ u 120=((active-1 : ℕ) : ℤ) := by
  let tr : List Merge.Words.Instruction := [.lit 240 0,.lit 241 1,.lit 242 2,.lit 243 3,
    .load 244 0 w.ptr len,.add 244 0 244 w.ptr len,.add 244 244 241 (w.ptr+len) 1,.sub 120 4 241 active 1]
  have high := w.above
  have ok : Merge.Words.valid w openWrites tr m := by
    simp [tr,openWrites,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.put,Merge.Words.Instruction.value,Finsupp.update_apply, *] <;> omega
  obtain ⟨safe,write,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w Query.openOps m at safe
  change writesIn openWrites Query.openOps m at write
  change evalBlock Query.openOps m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame write,?_,?_⟩
  all_goals rw [eqn]
  · constructor <;> simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply]
  · simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply]

private theorem get_dimension {a : Input} {w m d z xs ys b}
    (data : PacketData w (Request.terminal (a := a) d z xs ys b).payload m) (one : m 241=1) :
    let u := evalBlock getDim m
    Steps w (block getDim) m u 2 ∧ SameOutside ({40,81}:Finset ℕ) m u ∧ u 40=(a.n : ℤ) := by
  let tr : List Merge.Words.Instruction := [.add 81 0 241 w.ptr 1,.load 40 81 (w.ptr+1) a.n]
  have high := w.above
  have layout := Packet.read data
  have room := layout.room
  unfold Packet.bestPtr Packet.rightPtr Packet.leftPtr at room
  have base := data.base
  have dim := layout.dimension
  have ok : Merge.Words.valid w {40,81} tr m := by
    simp [tr,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.put,Merge.Words.Instruction.value,Finsupp.update_apply, *] <;> omega
  obtain ⟨safe,write,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w getDim m at safe
  change writesIn {40,81} getDim m at write
  change evalBlock getDim m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame write,?_⟩
  rw [eqn]
  simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value]

end LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
