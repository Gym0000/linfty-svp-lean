import LinftySVP.WordRAM.Simulation
import LinftySVP.Implementation.RepresentationBounds

/-! # Word and address safety for actual backend executions

Word-value safety follows from the existing oracle-free target machine theorem.
Address-space safety is separate. Dense capacity, code image and direct operand
addresses enter the chosen physical width; multiword magnitude size does not.
-/

namespace LinftySVP.WordRAM

open FasterSVP.GDD26.WordRAM

def directAddresses : Instr → List ℕ
  | .const d _ | .randBit d | .oracle d => [d]
  | .add d a b | .addCarry d a b | .sub d a b | .mul d a b | .mulHigh d a b |
    .div d a b | .mod d a b | .lt d a b => [d, a, b]
  | .load d a _ _ => [d, a]
  | .store a _ _ v => [a, v]
  | .jnz a target => [a, target]
  | .halt => []

def directLimit (P : Program) : ℕ := ((P.flatMap directAddresses).foldr max 0) + 1
def requiredWidth (P : Program) (capacity : ℕ) : ℕ :=
  Nat.clog 2 (capacity + P.length + directLimit P + 2)

theorem capacity_fits (P : Program) (capacity : ℕ) {w : ℕ}
    (hw : requiredWidth P capacity ≤ w) : capacity < 2 ^ w := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (capacity + P.length + directLimit P + 2)
  have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
  dsimp [requiredWidth] at hw hp
  omega

theorem code_fits (P : Program) (capacity : ℕ) {w : ℕ}
    (hw : requiredWidth P capacity ≤ w) : P.length < 2 ^ w := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (capacity + P.length + directLimit P + 2)
  have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
  dsimp [requiredWidth] at hw hp
  omega

theorem requiredWidth_exponential (P : Program) (capacity C degree n inputLength : ℕ)
    (h : capacity + P.length + directLimit P + 2 ≤
      Algorithm.exponentialPolyBound C degree n inputLength) :
    requiredWidth P capacity ≤ Nat.size C + 2 * n +
      degree * Nat.size (n + inputLength + 1) + 2 := by
  have hwidth : requiredWidth P capacity ≤
      Nat.size (capacity + P.length + directLimit P + 2) := by
    apply Nat.clog_le_of_le_pow
    exact (Nat.lt_size_self _).le
  have hsize := Nat.size_le_size h
  have hbudget := Implementation.exponentialPolyBound_addressBits C degree n inputLength
  exact hwidth.trans (hsize.trans hbudget)

end LinftySVP.WordRAM
