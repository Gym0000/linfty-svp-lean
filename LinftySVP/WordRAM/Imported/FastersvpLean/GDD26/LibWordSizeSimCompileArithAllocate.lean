import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSliceNonempty
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileRegister
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLiteral
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticSubtract
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimValues
import FastersvpLean.GDD26.ComposeCopyProof
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithFrame

/-! Fresh arithmetic output allocation and its persistent-state frame. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def arithFrame (f n : ℕ) : Finset ℕ := literalFrame 2 f n ∪ digitScratch

theorem arithFrame_register (f n j : ℕ)
    (hj : j = 112 ∨ j = ptr 2 ∨ j = len 2 ∨ (300 ≤ j ∧ j ≤ 344)) : ar j ∈ arithFrame f n := by
  rcases hj with rfl | rfl | rfl | hj
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_register _ _ _ (by simp)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  · exact Finset.mem_union_right _ (digitScratch_mem hj)

theorem arithFrame_off_one (f n : ℕ) : oneReg ∉ arithFrame f n :=
  Finset.notMem_union.mpr ⟨literalFrame_off_one 2 f n, digitScratch_off_one⟩

theorem arithFrame_off_register {f n j : ℕ}
    (hj : j ≠ 112 ∧ j ≠ ptr 2 ∧ j ≠ len 2 ∧ j < 300) : ar j ∉ arithFrame f n :=
  Finset.notMem_union.mpr ⟨literalFrame_off_register 2 f n j (by dsimp [ptr, len] at hj ⊢; omega),
    digitScratch_off_register (by omega)⟩

theorem arithFrame_off_below {f n i : ℕ} (hi : i < f) : laneAddr 1 i ∉ arithFrame f n :=
  Finset.notMem_union.mpr ⟨literalFrame_off_below hi, digitScratch_off_lane 1 i (by decide)⟩

theorem arithLoopFrame_sub (f n : ℕ) : arithLoopFrame f n ⊆ arithFrame f n := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    apply arithFrame_register
    simp only [arithRegs, Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hji := Finset.mem_Ico.mp hj
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_data (by omega)))

theorem allocate_two_trace (w p q B f n : ℕ) (C : Program)
    (hc : CallCodeAt C p ((allocate 2 310).code p q)) (M : Memory)
    (hf : M (ar 112) = f) (hn : M (ar 310) = n) (ho : M oneReg = 1)
    (hw : f + n < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    ∃ N, Trace w C B (arithFrame f n) p M 6 q N ∧
      N (ar (ptr 2)) = f ∧ N (ar (len 2)) = n ∧ N (ar 112) = f + n ∧
      N (ar 310) = n := by
  let W := arithFrame f n
  let R := M.update (ar (ptr 2)) f
  let S := R.update (ar (len 2)) n
  have ht0 : Trace w C B W p M 2 (p + 2) R := by
    simpa only [hf, mov_length] using mov_trace w p _ B (ptr 2) 112 C (Block.codeAt_left hc) W M
      (arithFrame_register _ _ _ (by simp)) (digitScratch_bound hB (by decide)) hm ho
  have hc1 := Block.codeAt_right (a := mov (ptr 2) 112) hc
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
  have ht1 : Trace w C B W (p + 2) R 2 (p + 2 + 2) S := by
    simpa only [S, R, Finsupp.update_apply, ar_eq_ar, ptr, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceEqDiff, ↓reduceIte, hn, mov_length] using mov_trace w _ _ B (len 2) 310 C
        (Block.codeAt_left hc1) W R (arithFrame_register _ _ _ (by simp))
        (digitScratch_bound hB (by decide)) (ht0.bound hm) hRo
  have hSo : S oneReg = 1 := by simp [S, Finsupp.update_apply, one_ne_ar, hRo]
  have hSf : S (ar 112) = f := by simp [S, R, Finsupp.update_apply, ar_eq_ar, ptr, len, hf]
  have hSn : S (ar 310) = n := by simp [S, R, Finsupp.update_apply, ar_eq_ar, ptr, len, hn]
  have ht2 := add_trace w _ q B 112 112 310 C (Block.codeAt_right hc1) W S
    (arithFrame_register _ _ _ (by simp)) (digitScratch_bound hB (by omega)) (ht1.bound (ht0.bound hm)) hSo
    (by rw [hSf, hSn]; exact hw)
  refine ⟨_, (ht0.trans ht1).trans ht2, ?_, ?_, ?_, ?_⟩
  all_goals simp [S, R, Finsupp.update_apply, ar_eq_ar, ptr, len, hf, hn]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
