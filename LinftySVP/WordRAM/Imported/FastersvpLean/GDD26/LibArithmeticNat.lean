import FastersvpLean.GDD26.ComposeBase
import FastersvpLean.GDD26.EncodingLemmas

/-!
# Binary addition and multiplication primitives

## Modelling notes

This module defines addition and multiplication on little-endian Boolean digit
lists, the digits used by `encNat`. Digit lists may have trailing zero digits;
`bitsToNat` gives their value. The lemma `usedCells_update_le` bounds the memory
extent after a write.

Appendix C.1.1 has no numbered binary-arithmetic lemma; theorem docstrings quote its
computational model without attributing a new lemma number to the paper.
-/

noncomputable section

namespace FasterSVP.GDD26.Lib.Binary

open WordRAM WordRAM.Compose

/-- Natural value of one binary digit. -/
def digit (b : Bool) : ℕ := if b then 1 else 0

/-- Low digit of a full adder. -/
def sumDigit (a b c : Bool) : Bool := xor (xor a b) c

/-- Carry digit of a full adder. -/
def carryDigit (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Little-endian addition with an incoming carry. The terminal carry is retained. -/
def addDigits : List Bool → List Bool → Bool → List Bool
  | [], [], false => []
  | [], [], true => [true]
  | a :: as, [], c => sumDigit a false c :: addDigits as [] (carryDigit a false c)
  | [], b :: bs, c => sumDigit false b c :: addDigits [] bs (carryDigit false b c)
  | a :: as, b :: bs, c => sumDigit a b c :: addDigits as bs (carryDigit a b c)

/-- Schoolbook multiplication, shifting the recursive partial product by one digit. -/
def mulDigits : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: as, bs => addDigits (if a then bs else []) (false :: mulDigits as bs) false

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
Updating one low register cannot extend memory beyond the containing register block. -/
theorem usedCells_update_le (m : ℕ →₀ ℕ) (a v B : ℕ)
    (hm : usedCells m ≤ B) (ha : a < B) : usedCells (m.update a v) ≤ B := by
  rw [usedCells_le_iff] at hm ⊢
  intro i hi
  by_cases hia : i = a
  · subst i
    exact ha
  · have hmi : m i ≠ 0 := by simpa [Finsupp.update_apply, hia] using hi
    exact hm i hmi

end FasterSVP.GDD26.Lib.Binary
