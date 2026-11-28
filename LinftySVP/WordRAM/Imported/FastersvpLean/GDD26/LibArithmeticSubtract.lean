import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticDivision
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticTrace

/-!
# An executable multiword subtraction loop

## Modelling notes

Operands are equally long little-endian Boolean arrays, with explicit zero
padding supplied by their caller. Lane zero is replaced by its difference;
lane one is read only. Scratch occupies eight fixed positions in lane two.
Only pointers, lengths, Boolean digits, and values at most three are held in
registers. In particular neither complete operand is required to fit in a word.
The certificate bounds every intermediate physical address, including scaled
stores, rather than deducing address bounds from word-valued registers.
This is a subroutine for the multiword division/normalization needed by
`divideVec_program`, not a certificate for the complete packet routine.
Appendix C.1.1 has no numbered subtraction or coding lemma.
-/

set_option linter.unusedSimpArgs false

noncomputable section

namespace FasterSVP.GDD26.Lib.Binary.Machine

open WordRAM WordRAM.Compose

/-- Fixed scratch positions, disjoint from both operand lanes and `oneReg`. -/
def ar (slot : ℕ) : ℕ := laneAddr 2 (slot + 1)

/-- Appendix C.1.1: "Bounds hold on every execution."
Distinct arithmetic scratch positions cannot alias. -/
@[simp] theorem ar_eq_ar (a b : ℕ) : ar a = ar b ↔ a = b := by
  simp [ar, laneAddr]

/-- Appendix C.1.1: "Bounds hold on every execution."
Neither digit lane aliases an arithmetic scratch register. -/
theorem ar_ne_lane (slot r p : ℕ) (hr : r < 2) : ar slot ≠ laneAddr r p := by
  dsimp [ar, laneAddr]
  omega

/-- Appendix C.1.1: "Bounds hold on every execution."
The permanent one register is outside all arithmetic scratch positions. -/
@[simp] theorem one_ne_ar (slot : ℕ) : oneReg ≠ ar slot := by
  dsimp [oneReg, ar, laneAddr]
  omega

end FasterSVP.GDD26.Lib.Binary.Machine
