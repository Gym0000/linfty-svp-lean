import LinftySVP.Layered.Impl.Terminal.SlotPrices
import LinftySVP.Layered.Impl.Terminal.Heavy

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination
open private difference_word from LinftySVP.Layered.Impl.Merge.Rank

def heavyReads : Ops := Machine.loadSlot 158 Machine.Slot.pitch ++ [.sub 159 158 Machine.one,.sub 159 159 157] ++
  Machine.loadSlot 103 Machine.Slot.dim ++ [.mul 160 103 158,.add 160 160 159] ++ Machine.loadSlot 161 Machine.Slot.counts ++
  [.add 161 161 160,.load 161 161]
def heavyProbe := heavyReads++[Named.Op.sub (162 : Fin 256) 161 141]
def heavyProbeRegs : Finset ℕ := {245,103,158,159,160,161,162}

private def loadTrace (r : Fin 256) (sp slot value : ℕ) : List Merge.Words.Instruction :=
  [.lit 245 slot,.add 245 244 245 sp slot,.load r 245 (sp+slot) value]

set_option maxHeartbeats 800000 in
theorem heavy_probe {w : Window} {m : Memory} (s n C x counts rank count : ℕ)
    (spill : m 244=s) (one : m 241=1) (mask : m 157=x) (pos : m 141=rank)
    (pitch : m (s+9)=C) (depth : m (s+37)=n) (array : m (s+16)=counts)
    (lo : 257 < s) (start : s+37 < counts) (xm : x < C) (cr : C ≤ w.hi) (nr : n ≤ w.hi)
    (rr : rank ≤ w.hi) (size : count ≤ w.hi) (room : counts+(n*C+(C-1-x)) < w.hi)
    (read : m (counts+(n*C+(C-1-x)))=(count : ℤ)) :
    let i := n*C+(C-1-x)
    let v := evalBlock heavyProbe m
    Steps w (block heavyProbe) m v 16 ∧ SameOutside heavyProbeRegs m v ∧
      v 160=(i : ℤ) ∧ v 103=(n : ℤ) ∧ v 162=(count : ℤ)-rank ∧ bits (v 162) ≤ (w.env 0).width := by
  intro i v
  let tr : List Merge.Words.Instruction := loadTrace 158 s 9 C++[.sub 159 158 241 C 1,.sub 159 159 157 (C-1) x]++
    loadTrace 103 s 37 n++[.mul 160 103 158 n C,.add 160 160 159 (n*C) (C-1-x)]++loadTrace 161 s 16 counts++
    [.add 161 161 160 counts i,.load 161 161 (counts+i) count]
  have ok : Merge.Words.valid w heavyProbeRegs tr m := by
    simp (disch := omega) [tr,loadTrace,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,
      Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,heavyProbeRegs,spill,one,mask,pos,
      pitch,depth,array,read,i,read] <;> omega
  obtain ⟨safe,f,eqn⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change safeBlock w heavyReads m at safe
  change writesIn heavyProbeRegs heavyReads m at f
  change evalBlock heavyReads m=_ at eqn
  let t := evalBlock heavyReads m
  have out : t 160=(i : ℤ) ∧ t 103=(n : ℤ) ∧ t 161=(count : ℤ) := by
    change evalBlock heavyReads m 160=_ ∧ evalBlock heavyReads m 103=_ ∧ evalBlock heavyReads m 161=_
    rw [eqn]; simp [tr,loadTrace,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply,i]
  have frame := evalBlock_frame f
  have old : t 141=rank := (frame 141 (by decide)).trans pos
  let foot : Ops := [.sub 162 161 141]
  have kw : addressBits rank ≤ (w.env 0).width := Merge.Rank.address_word w rr
  have cw : addressBits count ≤ (w.env 0).width := Merge.Rank.address_word w size
  have legal : safeBlock w foot t := by
    simp [foot,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,old,out.2.2,kw,cw]; omega
  have ff := block_frame (D := heavyProbeRegs) foot t (by decide)
  have flag : evalBlock foot t 162=(count : ℤ)-rank := by simp [foot,evalBlock,Named.Op.lower,bank,Op.eval,old,out.2.2]
  change Steps w (block (heavyReads++foot)) m (evalBlock (heavyReads++foot) m) 16 ∧ _
  dsimp only [v,heavyProbe]
  rw [Merge.Signed.eval_append]
  exact ⟨Merge.Sequence.blocks _ _ (Steps.block _ safe) (Steps.block _ legal),frame.trans ff,
    (by simpa [foot,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply] using out.1),
    (by simpa [foot,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply] using out.2.1),flag,
    flag ▸ difference_word w size rr⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek
