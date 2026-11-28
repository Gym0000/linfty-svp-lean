import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithmetic
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimValues
import FastersvpLean.GDD26.ComposeCopyProof
import FastersvpLean.GDD26.ComposeBase

/-! Compositional code lookups and small physical execution certificates. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary.Machine

namespace Block

theorem codeAt_left {C : Program} {p q : ℕ} {a b : Block}
    (hc : CallCodeAt C p ((a ⋙ b).code p q)) :
    CallCodeAt C p (a.code p (p + a.length)) := by
  intro j hj
  have h := hc j (by simp only [seq, List.length_append, a.sized, b.sized] at *; omega)
  simpa only [seq, List.getElem?_append_left hj] using h

theorem codeAt_right {C : Program} {p q : ℕ} {a b : Block}
    (hc : CallCodeAt C p ((a ⋙ b).code p q)) :
    CallCodeAt C (p + a.length) (b.code (p + a.length) q) := by
  intro j hj
  have hb : j < b.length := by simpa only [b.sized] using hj
  have h := hc (a.length + j) (by
    simp only [seq, List.length_append, a.sized, b.sized]; omega)
  change C[p + (a.length + j)]? =
    (a.code p (p + a.length) ++ b.code (p + a.length) q)[a.length + j]? at h
  rw [List.getElem?_append_right (by rw [a.sized]; omega), a.sized,
    Nat.add_sub_cancel_left] at h
  simpa only [Nat.add_assoc] using h

@[simp] theorem jump_get (p q target : ℕ) :
    ((jump target).code p q)[0]? = some (.jnz oneReg target) := rfl

@[simp] theorem raw_single_get_zero (p q : ℕ) (i : Instr)
    (hi : Program.Deterministic [i]) :
    ((raw [i] hi).code p q)[0]? = some i := rfl

@[simp] theorem raw_single_get_one (p q : ℕ) (i : Instr)
    (hi : Program.Deterministic [i]) :
    ((raw [i] hi).code p q)[1]? = some (.jnz oneReg q) := rfl

end Block
end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
