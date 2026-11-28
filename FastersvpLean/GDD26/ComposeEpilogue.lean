import FastersvpLean.GDD26.ComposePrologue

/-!
# GDD26: executable output copying

## Modelling notes

This module uses the unchanged natural-address word RAM. Caller memory occupies lane 0,
so its length header is already at physical address zero. Before the ascending copy loop
uses cells 1, 2, 4 and 5 for scratch, the first five logical output bits are normalized and
packed into cell 1. Later copying only reads logical indices greater than 5; the ascending
order prevents writes from corrupting later source cells. Decoding restores physical cells
1 through 5 without a separate temporary register. Copying stale cells beyond the output
length is harmless because `readOutput` ignores them. The executable code is provided here;
the complete loop simulation and its resource estimates are separate assembly obligations.
Appendix C.1.1 contains no numbered operational copy lemma, so theorem docstrings quote its
computational model without assigning a paper lemma number.
-/

noncomputable section
namespace FasterSVP.GDD26.WordRAM.Compose

/-- Normalize and save the caller's first five bits before allocating low scratch cells. -/
def outputPack : Program :=
  [.const 1 0, .const 5 0,
   .lt 4 5 3, .add 1 1 1, .add 1 1 4,
   .lt 4 5 6, .add 1 1 1, .add 1 1 4,
   .lt 4 5 9, .add 1 1 1, .add 1 1 4,
   .lt 4 5 12, .add 1 1 1, .add 1 1 4,
   .lt 4 5 15, .add 1 1 1, .add 1 1 4]

/-- Restore five packed bits without a separate temporary register, then halt. -/
def outputDecode : Program :=
  [.const 2 2, .mod 5 1 2, .div 1 1 2,
   .mod 4 1 2, .div 1 1 2, .mod 3 1 2, .div 1 1 2,
   .mod 2 1 2, .lt 1 2 1, .halt]

/-- Complete executable output block. `base` is its absolute code address. -/
def outputEpilogue (base : ℕ) : Program :=
  outputPack ++
  [.const 2 5, .const 5 1,
   .lt 4 2 0, .jnz 4 (base + 22), .jnz 5 (base + 26),
   .add 2 2 5, .load 4 2 3 0, .store 2 1 0 4, .jnz 5 (base + 19)] ++
  outputDecode

/-- Appendix C.1.1: "Time counts word operations."
Normalizing the five protected bits uses seventeen ordinary instructions. -/
theorem outputPack_length : outputPack.length = 17 := rfl

/-- Appendix C.1.1: "Time counts word operations."
The register-free final decoding and halt occupy ten instructions. -/
theorem outputDecode_length : outputDecode.length = 10 := rfl

/-- Appendix C.1.1: "Time counts word operations."
The output block has fixed code length, independently of the output length. -/
theorem outputEpilogue_length (base : ℕ) : (outputEpilogue base).length = 36 := by
  simp [outputEpilogue, outputPack_length, outputDecode_length]

/-- Appendix C.1.1: "Bounds hold on every execution."
The complete output epilogue contains only ordinary word-RAM instructions and a halt. -/
theorem outputEpilogue_plain (base : ℕ) :
    (outputEpilogue base).Deterministic ∧ (outputEpilogue base).OracleFree := by
  constructor <;>
    simp [Program.Deterministic, Program.OracleFree, outputEpilogue, outputPack, outputDecode]

end FasterSVP.GDD26.WordRAM.Compose
