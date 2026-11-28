import LinftySVP.WordRAM.CompilerArithmetic

/-! # One local polynomial and one dense arena for every source opcode

The exponential source-operation count is multiplied once. It is never used
as the argument of the arithmetic polynomial. The arena includes the whole
descriptor table, all native registers and all retained digit allocations.
-/

namespace LinftySVP.WordRAM.Compiler

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open FasterSVP.GDD26.Lib.Binary.Machine

def operations : List Signed.Operation := [.add, .sub, .mul, .ediv, .emod]

private structure Coefficients where
  time : ℕ
  allocation : ℕ
  time_eq : time = (operations.map Signed.Operation.timeCoefficient).sum
  allocation_eq : allocation = (operations.map Signed.Operation.allocationCoefficient).sum

/-- The fixed coefficients are checked once. Their exact equations remain
public, while later kernel transports need not normalize the expression tree. -/
private opaque coefficients : Coefficients :=
  ⟨(operations.map Signed.Operation.timeCoefficient).sum,
    (operations.map Signed.Operation.allocationCoefficient).sum, rfl, rfl⟩

def arithmeticTimeCoefficient : ℕ := coefficients.time
def arithmeticAllocationCoefficient : ℕ := coefficients.allocation

theorem arithmeticTimeCoefficient_eq :
    arithmeticTimeCoefficient = (operations.map Signed.Operation.timeCoefficient).sum :=
  coefficients.time_eq

theorem arithmeticAllocationCoefficient_eq :
    arithmeticAllocationCoefficient = (operations.map Signed.Operation.allocationCoefficient).sum :=
  coefficients.allocation_eq

theorem timeCoefficient_le (op : Signed.Operation) :
    op.timeCoefficient ≤ arithmeticTimeCoefficient := by
  rw [arithmeticTimeCoefficient_eq]
  cases op <;> simp only [operations, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] <;> omega

theorem allocationCoefficient_le (op : Signed.Operation) :
    op.allocationCoefficient ≤ arithmeticAllocationCoefficient := by
  rw [arithmeticAllocationCoefficient_eq]
  cases op <;> simp only [operations, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] <;> omega

def timeAllowance (L : ℕ) : ℕ := 1120 + 13 * L + arithmeticTimeCoefficient * (L + 1) ^ 3
def allocationAllowance (L : ℕ) : ℕ := arithmeticAllocationCoefficient * (L + 1) ^ 2 + 2 * L + 1

theorem arithmetic_time_allowance (op : Signed.Operation) (L : ℕ) :
    1115 + op.work L ≤ timeAllowance L := by
  have h := (op.work_polynomial L).trans (Nat.mul_le_mul_right _ (timeCoefficient_le op))
  dsimp [timeAllowance]
  omega

theorem arithmetic_allocation_allowance (op : Signed.Operation) (L : ℕ) :
    op.allocation L ≤ allocationAllowance L := by
  have h := (op.allocation_polynomial L).trans (Nat.mul_le_mul_right _ (allocationCoefficient_le op))
  dsimp [allocationAllowance]
  omega

theorem timeAllowance_polynomial (L : ℕ) :
    timeAllowance L ≤ (1133 + arithmeticTimeCoefficient) * (L + 1) ^ 3 := by
  have h1 : 1 ≤ (L + 1) ^ 3 :=
    (show 1 ≤ L + 1 by omega).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  have hL : L ≤ (L + 1) ^ 3 :=
    (Nat.le_succ L).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  dsimp [timeAllowance]
  nlinarith

theorem allocationAllowance_polynomial (L : ℕ) :
    allocationAllowance L ≤ (arithmeticAllocationCoefficient + 3) * (L + 1) ^ 2 := by
  dsimp [allocationAllowance]
  nlinarith [sq_nonneg (L : ℤ)]

def arenaCapacity (cells initialDigits steps L : ℕ) : ℕ :=
  denseCapacity (ar 751 + 1) tableBase cells initialDigits steps (allocationAllowance L)

theorem arena_registers (cells initialDigits steps L : ℕ) :
    ar 751 < arenaCapacity cells initialDigits steps L := by
  dsimp [arenaCapacity, denseCapacity]
  omega

theorem arena_table (cells initialDigits steps L : ℕ) :
    3 * (tableBase + 4 * cells) ≤ arenaCapacity cells initialDigits steps L :=
  denseCapacity_table ..

theorem arena_step (cells initialDigits steps L k frontier : ℕ) (hk : k < steps)
    (hf : frontier ≤ initialDigits + k * allocationAllowance L) :
    3 * (frontier + allocationAllowance L) ≤ arenaCapacity cells initialDigits steps L := by
  have h := Nat.mul_le_mul_right (allocationAllowance L) (show k + 1 ≤ steps by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  exact (Nat.mul_le_mul_left 3 (by omega :
    frontier + allocationAllowance L ≤ initialDigits + steps * allocationAllowance L)).trans
      (denseCapacity_digits ..)

end LinftySVP.WordRAM.Compiler
