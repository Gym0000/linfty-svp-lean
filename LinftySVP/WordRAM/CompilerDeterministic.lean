import LinftySVP.WordRAM.CompilerBudget
import LinftySVP.WordRAM.CompilerData
import LinftySVP.WordRAM.CompilerJump
import LinftySVP.WordRAM.CompilerState

/-! # Complete deterministic data and control instruction traces

The traces in this file include the actual private-register clearing. Data
instructions also execute the native source-PC update; conditional jumps run
their own charged PC update and physical jump. Thus their postconditions are
instruction-boundary invariants, ready for the shared stopped execution.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def dataInstruction (op : DataOperation) (next : ℕ) : Body :=
  clearPrivate.seq (op.body.seq (setNative sourcePC next))

def DataOperation.source : DataOperation → SourceInstr
  | .constant d z => .const d z
  | .load d a => .load d a
  | .store a v => .store a v

theorem data_instruction (op : DataOperation) (next target targetLabel nextLabel : ℕ) :
    instruction op.source next target targetLabel nextLabel = dataInstruction op next := by
  cases op <;> rfl

def dataInstructionWrites (op : DataOperation) (source : Algorithm.Memory)
    (frontier : ℕ) : Finset ℕ :=
  resetWrites privateRegisters ∪ op.writes source frontier ∪ {ar sourcePC}

set_option maxRecDepth 4000 in
theorem data_instruction_trace (op : DataOperation) (next cells w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((dataInstruction op next).code p q))
    (hi : DataOperation.Inputs op cells w capacity source m)
    (hnext : next < 2 ^ w) :
    ∃ out,
      Trace w C capacity (dataInstructionWrites op source (m (ar 112)))
        p m (1093 + op.work source) q out ∧
      MemoryInvariant cells (op.eval source) out ∧
      out (ar 112) = m (ar 112) + op.digits ∧
      out (ar sourcePC) = next := by
  have hcTail := body_second hc
  have hcNext := body_second hcTail
  have trClear := clearPrivate_trace w capacity p (p + clearPrivate.size) C (body_first hc) m
    hi.memory.one hi.live hi.registers
  let clean := resetMemory privateRegisters m
  have hiClean := reset_invariant cells source m hi.memory
  have hfront : clean (ar 112) = m (ar 112) := reset_reserved m 112 (Or.inl (by decide))
  have hiData : DataOperation.Inputs op cells w capacity source clean :=
    ⟨hiClean, hi.ranges, trClear.bound hi.live, hi.registers, hi.table,
      by rw [hfront]; exact hi.arena, hi.words⟩
  obtain ⟨result, trData, hiResult, hf, _⟩ := op.trace cells w capacity
    (p + clearPrivate.size) (p + clearPrivate.size + op.body.size)
      source clean C (body_first hcTail) hiData
  have hpc : ar sourcePC < capacity := by
    have h := hi.registers
    dsimp [ar, sourcePC, laneAddr] at h ⊢
    omega
  have trNext := set_native_trace w capacity _ q sourcePC next C hcNext result hiResult.one
    (trData.bound (trClear.bound hi.live)) hpc hnext
  let out := result.update (ar sourcePC) next
  have hfo : out (ar 112) = result (ar 112) := by
    simp [out, Finsupp.update_apply, ar_eq_ar, sourcePC]
  let writes := dataInstructionWrites op source (m (ar 112))
  have hclear : resetWrites privateRegisters ⊆ writes :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hdata : op.writes source (clean (ar 112)) ⊆ writes := by
    rw [hfront]
    exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  refine ⟨out, ?_, invariant_update cells sourcePC next _ result hiResult (by decide), ?_, ?_⟩
  · convert ((trClear.weaken hclear).trans (trData.weaken hdata)).trans
      (trNext.weaken Finset.subset_union_right) using 1
    omega
  · rw [hfo, hf, hfront]
  · simp [out]

theorem data_instruction_time_allowance (op : DataOperation) (source : Algorithm.Memory)
    (L : ℕ) (hwidth : Algorithm.bits (op.operand source) ≤ L) :
    1093 + op.work source ≤ timeAllowance L := by
  have h := (op.local_cost source L hwidth).1
  dsimp [timeAllowance]
  omega

theorem data_instruction_allocation_allowance (op : DataOperation) (source : Algorithm.Memory)
    (L : ℕ) (hwidth : Algorithm.bits (op.operand source) ≤ L) :
    op.digits ≤ allocationAllowance L := by
  have h := (op.local_cost source L hwidth).2
  dsimp [allocationAllowance]
  omega

def jumpInstruction (condition target next targetLabel nextLabel : ℕ) : Body :=
  clearPrivate.seq (jumpBody condition target next targetLabel nextLabel)

theorem jump_instruction (condition originalTarget next target targetLabel nextLabel : ℕ) :
    instruction (.jmpPos condition originalTarget) next target targetLabel nextLabel =
      jumpInstruction condition target next targetLabel nextLabel := rfl

def jumpInstructionWrites : Finset ℕ := resetWrites privateRegisters ∪ jumpWrites

set_option maxRecDepth 4000 in
theorem jump_instruction_trace
    (condition target next targetLabel nextLabel cells w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p
      ((jumpInstruction condition target next targetLabel nextLabel).code p q))
    (hi : MemoryInvariant cells source m) (ha : condition < cells)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity) (hw : capacity < 2 ^ w)
    (htarget : target < 2 ^ w) (hnext : next < 2 ^ w) :
    ∃ out,
      Trace w C capacity jumpInstructionWrites p m
        (1091 + if 0 < source condition then 11 else 12)
        (if 0 < source condition then targetLabel else nextLabel) out ∧
      MemoryInvariant cells source out ∧ out (ar 112) = m (ar 112) ∧
      out (ar sourcePC) = if 0 < source condition then target else next := by
  have trClear := clearPrivate_trace w capacity p (p + clearPrivate.size) C (body_first hc) m
    hi.one hm hreg
  let clean := resetMemory privateRegisters m
  have hiClean := reset_invariant cells source m hi
  have hfront : clean (ar 112) = m (ar 112) := reset_reserved m 112 (Or.inl (by decide))
  obtain ⟨out, trJump, hiOut, hf, hpc⟩ := jump_trace condition target next targetLabel nextLabel
    cells w capacity (p + clearPrivate.size) q source clean C (body_second hc) hiClean ha
      (trClear.bound hm) hreg htable hw htarget hnext
  exact ⟨out,
    (trClear.weaken Finset.subset_union_left).trans
      (trJump.weaken Finset.subset_union_right), hiOut, hf.trans hfront, hpc⟩

theorem jump_instruction_time_allowance (source : Algorithm.Memory) (condition L : ℕ) :
    (1091 + if 0 < source condition then 11 else 12) ≤ timeAllowance L := by
  dsimp [timeAllowance]
  split_ifs <;> omega

end LinftySVP.WordRAM.Compiler
