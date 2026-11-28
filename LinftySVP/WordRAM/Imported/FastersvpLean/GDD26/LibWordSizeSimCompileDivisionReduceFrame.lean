import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionSubTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionCompareTrace

/-! Comparison/subtraction preserve the dividend, divisor, and outer counter. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionReduce : Block := compare 21 1 ⋙ branch (ar 314)
  (assign 20 21 ⋙ set 343 0) (addSub true 21 1 22 ⋙ assign 20 22 ⋙ set 343 1)
def divisionReduceFrame (f n : ℕ) : Finset ℕ := divisionArithFrame f n ∪
  {ar (ptr 20), ar (len 20), ar 343}

theorem divisionReduceFrame_off_register {f n j : ℕ}
    (hj : j ≠ 112 ∧ j ≠ ptr 22 ∧ j ≠ len 22 ∧ j ≠ ptr 20 ∧ j ≠ len 20 ∧ j ≠ 343 ∧
      (j < 300 ∨ 314 < j)) : ar j ∉ divisionReduceFrame f n := by
  refine Finset.notMem_union.mpr ⟨Finset.notMem_union.mpr ⟨?_, divisionScratch_off_register hj.2.2.2.2.2.2⟩, ?_⟩
  · exact literalFrame_off_register _ _ _ _ (by dsimp [ptr, len] at hj ⊢; omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton, ar_eq_ar, not_or]; tauto
theorem divisionReduceFrame_off_below {f n i : ℕ} (hi : i < f) : laneAddr 1 i ∉ divisionReduceFrame f n := by
  refine Finset.notMem_union.mpr ⟨divisionArithFrame_off_below hi, ?_⟩
  simp [(ar_ne_lane _ 1 i (by decide)).symm]

theorem canonical_length_le_of_value_le (xs ys : List Bool) (hc : normalizeDigits xs = xs)
    (hv : bitsToNat xs ≤ bitsToNat ys) : xs.length ≤ ys.length := by
  calc
    xs.length = (bitsToNat xs).bits.length := congrArg List.length (hc.symm.trans (normalizeDigits_eq_bits xs))
    _ ≤ (bitsToNat ys).bits.length := by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hv
    _ = (normalizeDigits ys).length := congrArg List.length (normalizeDigits_eq_bits ys).symm
    _ ≤ ys.length := normalizeDigits_length ys

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
