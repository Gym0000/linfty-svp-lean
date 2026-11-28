import FastersvpLean.GDD26.ComposeBase

/-!
# GDD26: executable subroutine compiler blocks

## Modelling notes

This module uses precisely the instructions of `WordRAM.lean`. Logical subroutine
cells occupy lane 1; lane 2 contains a permanent one, a comparison temporary, and
one maximum register per source instruction. Eight physical instructions are
reserved per source instruction. The compiler redirects halts and out-of-range
jumps to a supplied return label. It is a subroutine compiler, not a complete
composite: executable query copying, cleanup loops, and entry/exit code must still
be supplied for `ComposeStatement`.

A store maximum records the index itself, not index plus one. This avoids overflow
at `2^w - 1`; cleanup must include the maximum endpoint. The maximum changes only
when a nonzero value is stored and the new index is larger. Appendix C.1.1 states
the model without numbered operational lemmas, so the docstrings quote that
appendix rather than attribute these compiler facts to a numbered paper lemma.
-/

noncomputable section
namespace FasterSVP.GDD26.WordRAM.Compose

/-- Scratch cell containing one throughout a compiled subroutine. -/
def oneReg : ℕ := laneAddr 2 0

end FasterSVP.GDD26.WordRAM.Compose
