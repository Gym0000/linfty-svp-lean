import LinftySVP.Layered.Impl.Terminal.OneSidedRow
import LinftySVP.Layered.Impl.Terminal.LightVisit

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination
def leftRegs : Finset ℕ := {154,157,235}

theorem read_left {w : Window} {m : Memory} {src masks pos id x : ℕ}
    (rp : m 146=src) (mp : m 147=masks) (cur : m 140=pos) (one : m 241=1) (two : m 242=2)
    (high : 257 < src) (separate : src+2*pos+1 < masks) (room : masks+id < w.hi) (value : x ≤ w.hi)
    (record : m (src+2*pos+1)=(id : ℤ)) (mask : m (masks+id)=(x : ℤ)) :
    let u := evalBlock NoPairs.leftOps m
    Steps w (block NoPairs.leftOps) m u 6 ∧ SameOutside leftRegs m u ∧ u 154=(id : ℤ) ∧ u 157=(x : ℤ) := by
  let tr : List Merge.Words.Instruction := [.mul 235 140 242 pos 2,.add 235 146 235 src (pos*2),.add 235 235 241 (src+2*pos) 1,
    .load 154 235 (src+2*pos+1) id,.add 157 147 154 masks id,.load 157 157 (masks+id) x]
  have ok : Merge.Words.valid w leftRegs tr m := by
    simp (disch := omega) [tr,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply,leftRegs,rp,mp,cur,one,two,record,mask,Nat.mul_comm pos 2] <;> omega
  obtain ⟨safe,f,eqn⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  change safeBlock w NoPairs.leftOps m at safe
  change writesIn leftRegs NoPairs.leftOps m at f
  change evalBlock NoPairs.leftOps m=_ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame f,?_,?_⟩ <;> rw [eqn] <;>
    simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply]

end LinftySVP.Layered.Main.Impl.Terminal.Seek
