import LinftySVP.WordRAM.CompilerConstant
import LinftySVP.WordRAM.CompilerIndirect

/-! # One public procedure interface for literals and indirect memory operations -/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

inductive DataOperation
  | constant (destination : ℕ) (value : ℤ)
  | load (destination address : ℕ)
  | store (address value : ℕ)

namespace DataOperation

def body : DataOperation → Body
  | .constant d z => Compiler.constant d z
  | .load d a => indirectLoad d a
  | .store a v => indirectStore a v

def eval (source : Algorithm.Memory) : DataOperation → Algorithm.Memory
  | .constant d z => source.update d z
  | .load d a => source.update d (source (source a).toNat)
  | .store a v => source.update (source a).toNat (source v)

def operand (source : Algorithm.Memory) : DataOperation → ℤ
  | .constant _ z => z
  | .load _ a | .store a _ => source a

def digits : DataOperation → ℕ
  | .constant _ z => z.toNat.bits.length + (-z).toNat.bits.length
  | _ => 0

def work (source : Algorithm.Memory) : DataOperation → ℕ
  | .constant _ z => 6 * (z.toNat.bits.length + (-z).toNat.bits.length) + 17
  | .load _ a | .store a _ => 13 * (source a).toNat.bits.length + 27

def writes (source : Algorithm.Memory) (frontier : ℕ) : DataOperation → Finset ℕ
  | .constant d z => constantWrites d frontier z
  | .load d _ => indirectLoadWrites d
  | .store a _ => indirectStoreWrites (source a).toNat

def Ranges (cells : ℕ) (source : Algorithm.Memory) : DataOperation → Prop
  | .constant d _ => d < cells
  | .load d a => d < cells ∧ a < cells ∧ (source a).toNat < cells
  | .store a v => a < cells ∧ v < cells ∧ (source a).toNat < cells

structure Inputs (op : DataOperation) (cells w capacity : ℕ) (source : Algorithm.Memory)
    (m : Machine.Memory) : Prop where
  memory : MemoryInvariant cells source m
  ranges : op.Ranges cells source
  live : usedCells m ≤ capacity
  registers : ar 751 < capacity
  table : 3 * (tableBase + 4 * cells) ≤ capacity
  arena : 3 * (m (ar 112) + op.digits) ≤ capacity
  words : capacity < 2 ^ w

def Result (op : DataOperation) (cells : ℕ) (source : Algorithm.Memory)
    (m out : Machine.Memory) : Prop :=
  MemoryInvariant cells (op.eval source) out ∧ out (ar 112) = m (ar 112) + op.digits ∧
    out (ar sourcePC) = m (ar sourcePC) ∧ Outside (op.writes source (m (ar 112))) m out

theorem trace (op : DataOperation) (cells w capacity p q : ℕ) (source : Algorithm.Memory)
    (m : Machine.Memory) (C : Program) (hc : CallCodeAt C p (op.body.code p q))
    (hi : Inputs op cells w capacity source m) :
    ∃ out, Trace w C capacity (op.writes source (m (ar 112))) p m (op.work source) q out ∧
      Result op cells source m out := by
  cases op with
  | constant d z =>
    obtain ⟨out, tr, ho, hf, hpc⟩ := constant_trace d cells w capacity p q z source m C hc
      hi.memory hi.ranges hi.live hi.registers hi.table
      (by simpa only [digits, Nat.add_assoc] using hi.arena) hi.words
    exact ⟨out, tr, ho, by simpa only [digits, Nat.add_assoc] using hf, hpc, tr.outside⟩
  | load d a =>
    obtain ⟨out, tr, ho, hf, hpc⟩ := indirect_load_trace d a cells w capacity p q source m C hc
      hi.memory hi.ranges.1 hi.ranges.2.1 hi.ranges.2.2 hi.live hi.registers hi.table
      (by simpa [digits] using hi.arena) hi.words
    exact ⟨out, tr, ho, by simpa [digits] using hf, hpc, tr.outside⟩
  | store a v =>
    obtain ⟨out, tr, ho, hf, hpc⟩ := indirect_store_trace a v cells w capacity p q source m C hc
      hi.memory hi.ranges.1 hi.ranges.2.1 hi.ranges.2.2 hi.live hi.registers hi.table
      (by simpa [digits] using hi.arena) hi.words
    exact ⟨out, tr, ho, by simpa [digits] using hf, hpc, tr.outside⟩

theorem local_cost (op : DataOperation) (source : Algorithm.Memory) (L : ℕ)
    (h : Algorithm.bits (op.operand source) ≤ L) : op.work source ≤ 13 * L + 27 ∧ op.digits ≤ 2 * L := by
  have hp := operandEnv_width (op.operand source) (op.operand source) L h h 0
  have hn := operandEnv_width (op.operand source) (op.operand source) L h h 1
  change (op.operand source).toNat.bits.length ≤ L at hp
  change (-(op.operand source)).toNat.bits.length ≤ L at hn
  cases op <;> simp only [operand, work, digits] at * <;> constructor <;> omega

end DataOperation
end LinftySVP.WordRAM.Compiler
