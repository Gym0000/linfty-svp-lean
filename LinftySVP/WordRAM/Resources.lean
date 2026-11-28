import LinftySVP.WordRAM.Simulation
import LinftySVP.WordRAM.SignedCompile

/-! # Local polynomial overhead and preservation of the exponential base

Only operand width is raised to a polynomial. Source execution counts are
multiplied once; allocation is linear in the number of source operations.
-/

namespace LinftySVP.WordRAM

/-- One controlled arena for descriptor cells and append-only digit allocations.
All source-step scratch allowances are reserved linearly. This conservative
layout suffices for Theorem 1.1's equal time and space exponents. -/
def denseCapacity (registers base cells initialDigits steps perStepDigits : ℕ) : ℕ :=
  registers + 3 * (base + 4 * cells + initialDigits + steps * perStepDigits) + 1

theorem denseCapacity_table (registers base cells initialDigits steps perStepDigits : ℕ) :
    3 * (base + 4 * cells) ≤ denseCapacity registers base cells initialDigits steps perStepDigits := by
  dsimp [denseCapacity]
  omega

theorem denseCapacity_digits (registers base cells initialDigits steps perStepDigits : ℕ) :
    3 * (initialDigits + steps * perStepDigits) ≤
      denseCapacity registers base cells initialDigits steps perStepDigits := by
  dsimp [denseCapacity]
  omega

theorem denseCapacity_exponential (registers base cells initialDigits steps perStepDigits : ℕ)
    (n X C D E d e f : ℕ) (hX : 1 ≤ X)
    (hfixed : registers + 3 * (base + 4 * cells + initialDigits) + 1 ≤ E * 3 ^ n * X ^ f)
    (hsteps : steps ≤ C * 3 ^ n * X ^ d) (hdigits : perStepDigits ≤ D * X ^ e) :
    denseCapacity registers base cells initialDigits steps perStepDigits ≤
      (E + 3 * C * D) * 3 ^ n * X ^ (d + e + f) := by
  have hprod := Nat.mul_le_mul hsteps hdigits
  have heq : (C * 3 ^ n * X ^ d) * (D * X ^ e) = C * D * 3 ^ n * X ^ (d + e) := by
    rw [pow_add]; ring
  rw [heq] at hprod
  have hde : X ^ (d + e) ≤ X ^ (d + e + f) := Nat.pow_le_pow_right hX (by omega)
  have hfe : X ^ f ≤ X ^ (d + e + f) := Nat.pow_le_pow_right hX (by omega)
  have hfixed' := hfixed.trans (Nat.mul_le_mul_left (E * 3 ^ n) hfe)
  have hprod' := hprod.trans (Nat.mul_le_mul_left (C * D * 3 ^ n) hde)
  dsimp [denseCapacity]
  nlinarith

namespace Signed.Operation

def timeCoefficient (op : Operation) : ℕ :=
  op.nodes * (512 * (2 * op.factor + 1) ^ 3 + 544) + 4

def allocationCoefficient (op : Operation) : ℕ :=
  op.nodes * (4 * (2 * op.factor + 1) ^ 2 + 4)

theorem work_polynomial (op : Operation) (L : ℕ) :
    op.work L ≤ op.timeCoefficient * (L + 1) ^ 3 := by
  have hbase : 2 * op.width L + 1 ≤ (2 * op.factor + 1) * (L + 1) := by
    dsimp [width]; nlinarith
  have hpow := Nat.pow_le_pow_left hbase 3
  have hunit : 1 ≤ (L + 1) ^ 3 := by have h := Nat.le_self_pow (by decide : 3 ≠ 0) (L + 1); omega
  dsimp [work, timeCoefficient, Multiword.Expr.timeAllowance, Multiword.work]
  rw [mul_pow] at hpow
  nlinarith

theorem allocation_polynomial (op : Operation) (L : ℕ) :
    op.allocation L ≤ op.allocationCoefficient * (L + 1) ^ 2 := by
  have hbase : 2 * op.width L + 1 ≤ (2 * op.factor + 1) * (L + 1) := by
    dsimp [width]; nlinarith
  have hpow := Nat.pow_le_pow_left hbase 2
  have hunit : 1 ≤ (L + 1) ^ 2 := by have h := Nat.le_self_pow (by decide : 2 ≠ 0) (L + 1); omega
  dsimp [allocation, allocationCoefficient, Multiword.Expr.allowance,
    Multiword.allocation, FasterSVP.GDD26.WordRAM.LibWordSize.Compile.longAllocation]
  rw [mul_pow] at hpow
  nlinarith

end Signed.Operation

end LinftySVP.WordRAM
