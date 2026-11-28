import LinftySVP.WordRAM.CompilerClear
import LinftySVP.WordRAM.Source

/-! # The shared compiler's representation invariant

The source memory is a dense-prefix descriptor table. Every old digit is below
the bump frontier. Native machine words hold only bounds, source PCs, pointers
and lengths. The signed source values themselves remain unbounded multiword
arrays. All hypotheses here are representation/range conditions on source data;
no source instruction is postulated to have a target implementation.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

theorem operation_depth_bound (op : Signed.Operation) : op.depth ≤ 50 := by
  cases op <;> decide

theorem operation_register_bound (op : Signed.Operation) :
    401 + 2 * op.depth ≤ 751 := by
  have h := operation_depth_bound op
  omega

def operandEnv (left right : ℤ) : ℕ → ℕ
  | 0 => (Signed.Pair.encode left).positive
  | 1 => (Signed.Pair.encode left).negative
  | 2 => (Signed.Pair.encode right).positive
  | 3 => (Signed.Pair.encode right).negative
  | _ => 0

theorem operandEnv_left (x y : ℤ) : Signed.left.eval (operandEnv x y) = Signed.Pair.encode x := by
  apply Signed.Pair.ext <;> rfl

theorem operandEnv_right (x y : ℤ) : Signed.right.eval (operandEnv x y) = Signed.Pair.encode y := by
  apply Signed.Pair.ext <;> rfl

theorem operandEnv_width (x y : ℤ) (L : ℕ) (hx : Algorithm.bits x ≤ L) (hy : Algorithm.bits y ≤ L) :
    ∀ i, ((operandEnv x y) i).bits.length ≤ L := by
  have positive (z : ℤ) (hz : Algorithm.bits z ≤ L) : z.toNat.bits.length ≤ L := by
    simpa only [Nat.size_eq_bits_len] using (Nat.size_le_size (by omega)).trans hz
  have negative (z : ℤ) (hz : Algorithm.bits z ≤ L) : (-z).toNat.bits.length ≤ L := by
    apply positive (-z)
    simpa [Algorithm.bits, FasterSVP.RAM.bits] using hz
  intro i
  match i with
  | 0 => exact positive x hx
  | 1 => exact negative x hx
  | 2 => exact positive y hy
  | 3 => exact negative y hy
  | _ + 4 => simp [operandEnv, Nat.bits]

structure MemoryInvariant (cells : ℕ) (source : Algorithm.Memory) (m : Machine.Memory) : Prop where
  table : Memory.Represents tableBase cells (m (ar 112)) source m
  one : m oneReg = 1
  two : m (ar 137) = 2
  unit_digit : m (laneAddr 1 0) = 1
  frontier_positive : 0 < m (ar 112)
  high_registers : ∀ j, 752 ≤ j → m (ar j) = 0

def RegistersEmpty (m : Machine.Memory) : Prop :=
  ∀ j, 352 ≤ j → m (ar j) = 0

theorem privateRegisters_contains {j : ℕ} (hlo : 352 ≤ j) (hhi : j ≤ 751) :
    j ∈ privateRegisters := by
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  exact ⟨j - 352, List.mem_range.mpr (by omega), by omega⟩

theorem reset_registers_empty (m : Machine.Memory)
    (hhigh : ∀ j, 752 ≤ j → m (ar j) = 0) : RegistersEmpty (resetMemory privateRegisters m) := by
  intro j hj
  rw [resetMemory_apply]
  by_cases h : j ≤ 751
  · simp [privateRegisters_contains hj h]
  · have hh := hhigh j (by omega)
    split_ifs <;> simp [hh]

theorem reset_reserved (m : Machine.Memory) (r : ℕ) (hr : r < 200 ∨ 345 ≤ r ∧ r ≤ 351) :
    resetMemory privateRegisters m (ar r) = m (ar r) := by
  rw [resetMemory_apply]
  have hn : r ∉ privateRegisters := by
    simp only [privateRegisters, List.mem_append, List.mem_map, List.mem_range, not_or, not_exists, not_and]
    constructor <;> intro i hi he <;> omega
  simp [hn]

theorem reset_invariant (cells : ℕ) (source : Algorithm.Memory) (m : Machine.Memory)
    (h : MemoryInvariant cells source m) :
    MemoryInvariant cells source (resetMemory privateRegisters m) := by
  have hf := reset_reserved m 112 (Or.inl (by decide))
  refine ⟨?_, by rw [resetMemory_one]; exact h.one,
    by rw [reset_reserved m 137 (Or.inl (by decide))]; exact h.two,
    ?_, by rw [hf]; exact h.frontier_positive, ?_⟩
  · rw [hf]
    exact h.table.frame (clearPrivate_frame _ m) le_rfl
  · rw [(clearPrivate_frame (m (ar 112)) m).2 0 h.frontier_positive]
    exact h.unit_digit
  · intro j hj
    exact reset_registers_empty m h.high_registers j (by omega)

end LinftySVP.WordRAM.Compiler
