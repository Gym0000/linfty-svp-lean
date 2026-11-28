import LinftySVP.Layered.Impl.Terminal.SeekPending

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination
open private Machine.nextRow from LinftySVP.Layered.Impl.Terminal.Next

def advanceWrites (s : ℕ) : Finset ℕ := {140,141,245,s+24,s+25}

theorem advance_row {w : Window} {m : Memory} (s i left bit : ℕ)
    (spill : m 244=s) (one : m 241=1) (current : m 140=i) (end_ : m 151=left) (mode : m 145=bit)
    (low : 257 < s) (room : s+25 < w.hi) (step : i+1 ≤ w.hi) (lv : left ≤ w.hi) (small : bit ≤ 1) :
    ∃ u, Steps w Machine.nextRow m u 8 ∧ SameOutside (advanceWrites s) m u ∧
      u 140=((i+1 : ℕ):ℤ) ∧ u (s+24)=((i+1 : ℕ):ℤ) ∧ u 141=((left*bit : ℕ):ℤ) ∧ u (s+25)=((left*bit : ℕ):ℤ) := by
  let tr : List Merge.Words.Instruction := [.add 140 140 241 i 1,.lit 245 24,.add 245 244 245 s 24,
    .store 245 140 (s+24) (i+1),.mul 141 151 145 left bit,.lit 245 25,.add 245 244 245 s 25,.store 245 141 (s+25) (left*bit)]
  have le : left*bit ≤ left := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left left small
  have ok : Merge.Words.valid w (advanceWrites s) tr m := by
    simp (disch := omega) [tr,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,
      Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,advanceWrites,spill,one,current,end_,mode] <;> omega
  obtain ⟨safe,writes,run⟩ := Merge.Words.trace (by change 256 < w.hi; omega) ok
  exact ⟨evalBlock (tr.map Merge.Words.Instruction.op) m,Steps.block _ safe,evalBlock_frame writes,by rw [run]; simp (disch := omega) [tr,Merge.Words.replay,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply] <;> (repeat' split) <;> omega⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek
