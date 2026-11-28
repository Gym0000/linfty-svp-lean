import LinftySVP.Layered.Impl.Terminal.Packet
import LinftySVP.Layered.Impl.Merge.Words

/-! Initialize the terminal loop directly from the immutable incoming packet.
A zero occurrence-word count skips the entire loop. The first incumbent buffer
is the suffix of the original packet. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit

def startOps : Ops :=
  [.const 13 1, .const 14 2, .add 81 0 13, .load 40 81, .mul 18 14 40,
   .load 80 1, .sub 16 80 18, .const 25 0,
   .mul 84 18 18, .const 85 5, .mul 85 85 40, .add 84 84 85,
   .const 85 9, .add 84 84 85, .load 83 0, .sub 4 83 84]

def terminalStart : Text := block startOps

namespace Start
open Merge

def bankWrites : Finset ℕ := Finset.Ico 3 256

private def annotation (w : Window) (n l r : ℕ) : List Words.Instruction :=
  let width := 2*n
  let src := Packet.bestPtr w n l r
  let fixed := fixedWords n
  let extra := dataWords n l r
  [.lit 13 1, .lit 14 2, .add 81 0 13 w.ptr 1, .load 40 81 (w.ptr+1) n, .mul 18 14 40 2 n,
   .load 80 1 257 (src+width), .sub 16 80 18 (src+width) width, .lit 25 0,
   .mul 84 18 18 width width, .lit 85 5, .mul 85 85 40 5 n, .add 84 84 85 (width*width) (5*n),
   .lit 85 9, .add 84 84 85 (width*width+5*n) 9, .load 83 0 w.ptr (fixed+extra),
   .sub 4 83 84 (fixed+extra) fixed]

/-- All initialized words survive as observations of this particular return.
The outer loop tests 4 directly. Register 25 is the current outcome tag. -/
structure Ready (w : Window) (n l r : ℕ) (best : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  breakReg : m 1 = 257
  top : m 2 = w.hi
  guard : m 4 = (dataWords n l r : ℤ)
  dimension : m 40 = n
  originalBreak : m 80 = ((Packet.bestPtr w n l r+2*n : ℕ) : ℤ)
  source : m 16 = (Packet.bestPtr w n l r : ℤ)
  count : m 18 = ((2*n : ℕ) : ℤ)
  tag : m 25 = 0
  words : Packet.Stored m (Packet.bestPtr w n l r) best

local macro "start_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [annotation,Words.valid,Words.replay,Words.Instruction.legal,
    Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,
    bankWrites, fixedWords, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | assumption | rfl) | skip))

theorem path {w m n l r best} (h : Packet.InputData w n l r best m) :
    let u := evalBlock startOps m
    Steps w terminalStart m u 16 ∧ SameOutside bankWrites m u ∧ Ready w n l r best u := by
  have high := w.above
  obtain ⟨base,breakReg,top,len,dim,_,_,brk,room,stored⟩ := h
  have lengthAddr : w.ptr + (fixedWords n + dataWords n l r) + 1 = Packet.bestPtr w n l r + 2*n := by
    unfold Packet.bestPtr Packet.rightPtr Packet.leftPtr fixedWords dataWords
    ring
  have cap : w.ptr + ((2*n)*(2*n)+5*n+9 + dataWords n l r) + 1 ≤ w.hi := by
    rw [← lengthAddr] at room
    exact room
  have srcLo := Packet.source_room w n l r
  have nbound : 2*n ≤ w.hi := by omega
  have all : Words.valid w bankWrites (annotation w n l r) m := by
    start_words
  obtain ⟨safe,touched,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) all
  change safeBlock w startOps m at safe
  change writesIn bankWrites startOps m at touched
  change evalBlock startOps m = Words.replay (annotation w n l r) m at eqn
  have frame := evalBlock_frame touched
  refine ⟨Steps.block _ safe,frame,⟨(frame 0 (by decide)).trans base,
    (frame 1 (by decide)).trans breakReg,(frame 2 (by decide)).trans top,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals try (rw [eqn]; start_words; done)
  intro i hi
  exact (frame _ (by simp [bankWrites,Finset.mem_Ico]; omega)).trans (stored i hi)

end Start
end LinftySVP.Layered.Main.Impl.Terminal
