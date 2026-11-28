import LinftySVP.Layered.Impl.Terminal.Calls
import LinftySVP.Layered.Impl.Terminal.End

/-! C11 work-check marshalling and readback. The first three spill words
hold the child pointer, the incumbent source and the number of vector words.
Only the success path reads the child remainder at offset two. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit

namespace Budget
def tagZero : Ops := [.const 13 1,.add 12 7 13,.store 12 8]
def stageWrites (c : Window) := Leaf.prepareWrites c ∪ ({13,12,c.ptr+1} : Finset ℕ)

structure Staged (w c : Window) (left fee : ℕ) (m : Memory) : Prop where
  parent : m 0 = w.ptr
  child : m 7 = c.ptr
  zero : m 8 = 0
  link : m (c.ptr-1) = w.ptr
  data : PacketData c [0, left, fee] (m.update 0 c.ptr)

def resumeOps : Ops :=
  [.const 8 0,.add 16 4 8,.add 18 9 8,.add 25 5 8,
   .sub 26 8 5,.const 3 0,.const 4 0,.const 44 0]
def remainderOps : Ops := [.const 13 2,.add 12 7 13,.load 44 12,.const 3 1]
def saveOps : Ops := [.load 12 0,.add 12 0 12,.const 13 4,.add 12 12 13,.store 12 44]

def bankWrites : Finset ℕ := Finset.Ico 3 45 ∪ {ctl}
end Budget

def prepareReportBudget : Text := .seq Leaf.leafLimitPrepare (block Budget.tagZero)
def receiveReportBudget : Text :=
  .seq Leaf.leafLimitReceive (.seq (block Budget.resumeOps)
    (.seq (.ifPos 26 .skip (block Budget.remainderOps)) (block Budget.saveOps)))

namespace Budget
open Merge

theorem prepare_path {w c : Window} {left fee : ℕ} {m : Memory}
    (top : c.hi = w.hi) (parent : w.ptr ≤ w.hi) (above : 258 < c.ptr) (room : c.ptr+4 ≤ c.hi)
    (base : m 0 = w.ptr) (br : m 1 = 257) (hi : m 2 = w.hi)
    (child : m 7 = c.ptr) (l : m 9 = (left : ℤ)) (f : m 10 = (fee : ℤ))
    (lw : bits (left : ℤ) ≤ (w.env 0).width) (fw : bits (fee : ℤ) ≤ (w.env 0).width) :
    ∃ u, Steps w prepareReportBudget m u (Leaf.prepareCost+3) ∧
      SameOutside (stageWrites c) m u ∧ Staged w c left fee u := by
  obtain ⟨v,first,frame,info⟩ := Leaf.prepare_path top parent above room base br hi child l f lw fw
  let ops : List Words.Instruction := [.lit 13 1,.add 12 7 13 c.ptr 1,.store 12 8 (c.ptr+1) 0]
  have equalTop := top
  have cv := info.child
  have zv := info.zero
  have valid : Words.valid w {13,12,c.ptr+1} ops v := by
    simp [ops,Words.valid,Words.Instruction.legal,Words.Instruction.dest,Words.Instruction.put,
      Words.Instruction.value,Finsupp.update_apply,cv,zv]
    omega
  obtain ⟨safe,touched,replay⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) valid
  change safeBlock w tagZero v at safe
  change writesIn {13,12,c.ptr+1} tagZero v at touched
  let u := evalBlock tagZero v
  change u = Words.replay ops v at replay
  have rest := evalBlock_frame touched
  have keep (i : ℕ) (h₁ : i ≠ 13) (h₂ : i ≠ 12) (h₃ : i ≠ c.ptr+1) : u i = v i :=
    rest i (by simp [h₁,h₂,h₃])
  have tag : u (c.ptr+1) = 0 := by simp [replay,ops,Words.replay,Words.Instruction.put,
    Words.Instruction.dest,Words.Instruction.value]
  refine ⟨u,first.seq (Steps.block _ safe),(frame.mono Finset.subset_union_left).trans
    (rest.mono Finset.subset_union_right),⟨(keep 0 (by decide) (by decide) (by omega)).trans info.parent,
    (keep 7 (by decide) (by decide) (by omega)).trans cv,
    (keep 8 (by decide) (by decide) (by omega)).trans zv,
    (keep _ (by omega) (by omega) (by omega)).trans info.backlink,?_⟩⟩
  have hold (i : ℕ) (nz : i ≠ 0) (h₁ : i ≠ 13) (h₂ : i ≠ 12) (h₃ : i ≠ c.ptr+1) :
      (u.update 0 c.ptr) i = (v.update 0 c.ptr) i := by simp [Finsupp.update_apply,nz,keep i h₁ h₂ h₃]
  let out := info.data
  refine ⟨by simp,(hold 1 (by decide) (by decide) (by decide) (by omega)).trans out.brkReg,
    (hold 2 (by decide) (by decide) (by decide) (by omega)).trans out.top,
    (hold 257 (by decide) (by decide) (by decide) (by omega)).trans out.brk,out.room,
    (hold _ (by omega) (by omega) (by omega) (by omega)).trans out.head,?_⟩
  intro i lt
  have ix : i < 3 := lt
  interval_cases i
  · simpa [Finsupp.update_apply] using tag
  · exact (hold _ (by omega) (by omega) (by omega) (by omega)).trans (out.word 1 (by simp))
  · exact (hold _ (by omega) (by omega) (by omega) (by omega)).trans (out.word 2 (by simp))

structure Restored (src size : ℕ) (tag : ℤ) (m : Memory) : Prop where
  incumbent : m 16 = src
  words : m 18 = size
  status : m 25 = tag
  stop : m 26 = -tag
  live : m 3 = 0
  loop : m 4 = 0
  rest : m 44 = 0

theorem bankLow {i : ℕ} (lt : 256 < i) : i ∉ bankWrites := by
  simp [bankWrites,show ctl = 256 by rfl]; omega

theorem resume {w c : Window} {m : Memory} {src size : ℕ} {tag : ℤ}
    (h : Leaf.Resumed c src size tag m) (room : ctl < w.hi)
    (sw : bits (src : ℤ) ≤ (w.env 0).width) (nw : bits (size : ℤ) ≤ (w.env 0).width)
    (tw : bits tag ≤ (w.env 0).width) :
    let u := evalBlock resumeOps m
    Steps w (block resumeOps) m u 8 ∧ SameOutside bankWrites m u ∧ Restored src size tag u := by
  obtain ⟨_,rs,rn,rt⟩ := h
  change 256 < w.hi at room
  have sw' : addressBits src ≤ (w.env 0).width := sw
  have nw' : addressBits size ≤ (w.env 0).width := nw
  have zero : bits (0 : ℤ) = 0 := rfl
  have safe : safeBlock w resumeOps m := by
    simp [resumeOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Finsupp.update_apply,memoryAddresses,operands,rs,rn,rt,sw',nw',tw,zero]
    omega
  have touch : writesIn bankWrites resumeOps m := by
    simp [resumeOps,writesIn,Named.Op.lower,bank,Op.writeAddress,bankWrites]
  exact ⟨Steps.block _ safe,evalBlock_frame touch,by
    constructor <;> simp [resumeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rs,rn,rt]⟩

theorem load_remainder {w c : Window} {m : Memory} {rest : ℕ}
    (child : m 7 = c.ptr) (read : m (c.ptr+2) = (rest : ℤ)) (room : c.ptr+2 < w.hi)
    (wide : bits (rest : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock remainderOps m
    Steps w (block remainderOps) m u 4 ∧ SameOutside ({3,12,13,44} : Finset ℕ) m u ∧
      u 44 = rest ∧ u 3 = 1 := by
  have above := c.above
  have ptr := Leaf.address_word (w := w) (show c.ptr ≤ w.hi by omega)
  have two : bits (2 : ℤ) ≤ (w.env 0).width := Leaf.address_word (w := w) (show 2 ≤ w.hi by omega)
  have addr : bits ((c.ptr : ℤ)+2) ≤ (w.env 0).width := by
    simpa using Leaf.address_word (w := w) room.le
  have low : c.ptr+2 ≠ 12 ∧ c.ptr+2 ≠ 13 := by omega
  have nt : ((c.ptr : ℤ)+2).toNat = c.ptr+2 := by omega
  have safe : safeBlock w remainderOps m := by
    simp [remainderOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,child,nt,
      read,two,addr,low.1,low.2]
    change addressBits rest ≤ (w.env 0).width at wide
    change addressBits c.ptr ≤ (w.env 0).width at ptr
    have one : bits (1 : ℤ) ≤ (w.env 0).width := Leaf.address_word (w := w) (show 1 ≤ w.hi by omega)
    omega
  have touch : writesIn ({3,12,13,44} : Finset ℕ) remainderOps m := by
    simp [remainderOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩ <;>
    simp [remainderOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,child,nt,low.1,low.2,read]

end Budget
end LinftySVP.Layered.Main.Impl.Terminal
