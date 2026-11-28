import FastersvpLean.GDD26.ComposePrologue
import FastersvpLean.GDD26.ComposeProgram
import FastersvpLean.GDD26.ComposeSim
import FastersvpLean.GDD26.ComposeBase
import FastersvpLean.GDD26.ComposeEpilogue

/-!
# Executing carry-safe call addresses

## Modelling notes

The memory and instruction semantics are unchanged. The half index and parity
are calculated by ten charged instructions, rather than by an extra address
primitive. Natural bit addresses may exceed the word modulus; only the half
index is stored in a word. Appendix C.1.1 has no numbered operational lemma for
this calculation, so the docstrings quote its computational model.
-/

noncomputable section
namespace FasterSVP.GDD26.WordRAM.Compose

/-- A finite instruction list occurs at an absolute counter in a surrounding program. -/
def CallCodeAt (C : Program) (base : ℕ) (block : Program) : Prop :=
  ∀ j < block.length, C[base + j]? = block[j]?

/-- Appendix C.1.1: "Time counts word operations."
A block concatenated after a prefix is found at that prefix's length. -/
theorem callCodeAt_append (pre block post : Program) :
    CallCodeAt (pre ++ (block ++ post)) pre.length block := by
  intro j hj
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact List.getElem?_append_left hj

end FasterSVP.GDD26.WordRAM.Compose
