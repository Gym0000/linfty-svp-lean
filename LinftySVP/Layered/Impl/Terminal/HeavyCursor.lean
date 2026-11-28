import LinftySVP.Layered.Impl.Terminal.HeavyProbe

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination
def enterRank := Machine.loadSlot 107 Machine.Slot.links ++ [.mul 160 160 Machine.three,.add 107 107 160,
  Machine.mov 108 141,.const 104 1,.const 106 2]
def rankRegs : Finset ℕ := {104,106,107,108,160,245}

theorem enter_rank {w : Window} {m : Memory} {s n index links rank : ℕ}
    (spill : m 244=s) (atLinks : m (s+19)=links) (depth : m 103=n) (ix : m 160=index)
    (zero : m 240=0) (three : m 243=3) (position : m 141=rank)
    (low : 257 < s) (fields : s+19 < w.hi) (space : links+3*index ≤ w.hi) (kr : rank ≤ w.hi) :
    let v := evalBlock enterRank m
    Steps w (block enterRank) m v 8 ∧ SameOutside rankRegs m v ∧ Heavy.Cursor v n (links+3*index) rank := by
  obtain ⟨get,f,ln⟩ := DirectoryBank.load (w := w) 107 spill atLinks low fields (Merge.Rank.address_word w (by omega))
  let t := evalBlock (Machine.loadSlot 107 19) m
  let tail : Ops := [.mul 160 160 Machine.three,.add 107 107 160,Machine.mov 108 141,.const 104 1,.const 106 2]
  let trace : List Merge.Words.Instruction := [.mul 160 160 243 index 3,.add 107 107 160 links (index*3),
    .add 108 141 240 rank 0,.lit 104 1,.lit 106 2]
  have t0 : t 240=0 := (f 240 (by decide)).trans zero
  have t3 : t 243=3 := (f 243 (by decide)).trans three
  have ti : t 160=(index : ℤ) := (f 160 (by decide)).trans ix
  have tk : t 141=(rank : ℤ) := (f 141 (by decide)).trans position
  have tl : t 107=(links : ℤ) := ln
  have good : Merge.Words.valid w rankRegs trace t := by
    simp [trace,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply,rankRegs,t0,t3,ti,tk,tl,Nat.mul_comm index 3] <;> omega
  obtain ⟨safe,write,replay⟩ := Merge.Words.trace (by change 256 < w.hi; omega) good
  change safeBlock w tail t at safe
  change writesIn rankRegs tail t at write
  change evalBlock tail t=_ at replay
  have frame := (f.mono (by decide : ({245,107}:Finset ℕ) ⊆ rankRegs)).trans (evalBlock_frame write)
  change Steps w (block (Machine.loadSlot 107 19++tail)) m (evalBlock (Machine.loadSlot 107 19++tail) m) 8 ∧ _
  dsimp only [enterRank]
  rw [Merge.Signed.eval_append]
  refine ⟨Merge.Sequence.blocks _ _ get (Steps.block _ safe),frame,⟨(frame 103 (by decide)).trans depth,?_,?_,?_,?_⟩⟩
  all_goals change evalBlock tail t _=_; rw [replay]; simp [trace,Merge.Words.replay,Merge.Words.Instruction.put,
    Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,Nat.mul_comm index 3]

theorem select_id {w : Window} {m : Memory} {id : ℕ} (value : m 109=(id : ℤ)) (zero : m 240=0) (bound : id ≤ w.hi)
    (room : 256 < w.hi) :
    Steps w (.atom (Machine.mov 155 109)) m (m.update 155 id) 1 := by
  have i : addressBits id ≤ (w.env 0).width := Merge.Rank.address_word w bound
  simpa [Machine.mov,Named.Op.lower,bank,Op.eval,value,zero] using
    Steps.atom (w := w) (m := m) (Machine.mov 155 109) (by intro r h; cases h) (by
      simp [safeOp,Machine.mov,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,value,zero,i,show bits 0=0 by rfl]; omega)

end LinftySVP.Layered.Main.Impl.Terminal.Seek
