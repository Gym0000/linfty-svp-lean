import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLiteral
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticSubtract
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimValues
import FastersvpLean.GDD26.ComposeCopyProof
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize
import FastersvpLean.GDD26.ComposeBase
import FastersvpLean.GDD26.EncodingLemmas
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithmetic

/-! Complete two-operand prefixes. Both reads share one allocation envelope;
the second read preserves the first descriptor and its immutable digits. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem Block.seq_assoc_code (a b c : Block) (p q : ℕ) :
    ((a ⋙ b) ⋙ c).code p q = (a ⋙ (b ⋙ c)).code p q := by
  simp only [Block.seq, List.append_assoc, Nat.add_assoc]

theorem Block.codeAt_pair {C : Program} {p q : ℕ} {a b c : Block}
    (hc : CallCodeAt C p ((a ⋙ b ⋙ c).code p q)) :
    CallCodeAt C p ((a ⋙ b).code p (p + (a ⋙ b).length)) := by
  rw [← Block.seq_assoc_code] at hc
  exact Block.codeAt_left hc

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
