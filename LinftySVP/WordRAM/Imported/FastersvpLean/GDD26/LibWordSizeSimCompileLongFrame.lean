import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLongArithmetic
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithAllocate
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileReadPair

/-! Persistent-state frames for arithmetic with temporary division descriptors. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary.Machine

theorem longFrame_off_one (f n : ℕ) : oneReg ∉ longFrame f n :=
  Finset.notMem_union.mpr ⟨arithFrame_off_one _ _, by simp [one_ne_ar]⟩

theorem longFrame_off_register {f n j : ℕ} (hj : j < 200 ∧ j ≠ 112) : ar j ∉ longFrame f n := by
  refine Finset.notMem_union.mpr ⟨arithFrame_off_register (by dsimp [ptr, len]; omega), ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, ar_eq_ar, not_or, ptr, len]
  omega

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
