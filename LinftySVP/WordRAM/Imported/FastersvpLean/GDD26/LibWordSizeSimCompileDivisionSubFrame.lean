import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionScratch
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSliceNonempty
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileRegister
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLiteral
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticSubtract
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimValues
import FastersvpLean.GDD26.ComposeCopyProof
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithFrame
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionCompareBody

/-! Fresh arithmetic output allocation and its persistent-state frame. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionArithFrame (f n : ℕ) : Finset ℕ := literalFrame 22 f n ∪ divisionScratch

theorem divisionArithFrame_register (f n j : ℕ)
    (hj : j = 112 ∨ j = ptr 22 ∨ j = len 22 ∨ (300 ≤ j ∧ j ≤ 314)) : ar j ∈ divisionArithFrame f n := by
  rcases hj with rfl | rfl | rfl | hj
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_register _ _ _ (by simp)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  · exact Finset.mem_union_right _ (divisionScratch_mem hj)

theorem divisionArithFrame_off_one (f n : ℕ) : oneReg ∉ divisionArithFrame f n :=
  Finset.notMem_union.mpr ⟨literalFrame_off_one 22 f n, divisionScratch_off_one⟩

theorem divisionArithFrame_off_register {f n j : ℕ}
    (hj : j ≠ 112 ∧ j ≠ ptr 22 ∧ j ≠ len 22 ∧ j < 300) : ar j ∉ divisionArithFrame f n :=
  Finset.notMem_union.mpr ⟨literalFrame_off_register 22 f n j (by dsimp [ptr, len] at hj ⊢; omega),
    divisionScratch_off_register (by omega)⟩

theorem divisionArithFrame_off_below {f n i : ℕ} (hi : i < f) : laneAddr 1 i ∉ divisionArithFrame f n :=
  Finset.notMem_union.mpr ⟨literalFrame_off_below hi, divisionScratch_off_lane 1 i (by decide)⟩

theorem divisionArithLoopFrame_sub (f n : ℕ) : arithLoopFrame f n ⊆ divisionArithFrame f n := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    apply divisionArithFrame_register
    simp only [arithRegs, Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hji := Finset.mem_Ico.mp hj
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_data (by omega)))

structure DivisionArithData (xs ys : List Bool) (vp vq f n : ℕ) (M : Memory) : Prop extends
    DivisionCompareData xs ys vp vq n M where
  two : M (ar 137) = 2
  outPtr : M (ar (ptr 22)) = f

theorem DivisionArithData.frame {xs ys vp vq f n M N} (h : DivisionArithData xs ys vp vq f n M)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f)
    (hf : Outside (arithLoopFrame f n) M N) : DivisionArithData xs ys vp vq f n N := by
  have hreg (j : ℕ) (hj : j ∉ arithRegs) : N (ar j) = M (ar j) :=
    hf _ (arithLoopFrame_off_register hj)
  refine ⟨⟨(hreg _ (by decide)).trans h.leftPtr, (hreg _ (by decide)).trans h.leftLen, ?_,
    (hreg _ (by decide)).trans h.rightPtr, (hreg _ (by decide)).trans h.rightLen, ?_,
    (hf _ (arithLoopFrame_off_one f n)).trans h.one, (hreg _ (by decide)).trans h.limit⟩,
    (hreg _ (by decide)).trans h.two, (hreg _ (by decide)).trans h.outPtr⟩
  · intro i hi; rw [hf _ (arithLoopFrame_off_below (by omega))]; exact h.leftDigits i hi
  · intro i hi; rw [hf _ (arithLoopFrame_off_below (by omega))]; exact h.rightDigits i hi

def divisionArithBody (s : Bool) : Block := getDigit 305 21 311 ⋙ getDigit 306 1 311 ⋙
  digitStep s ⋙ add 309 (ptr 22) 311 ⋙ store 309 1 308 ⋙ inc 311

theorem division_allocate_trace (w p q B f n : ℕ) (C : Program)
    (hc : CallCodeAt C p ((allocate 22 310).code p q)) (M : Memory)
    (hf : M (ar 112) = f) (hn : M (ar 310) = n) (ho : M oneReg = 1)
    (hw : f + n < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    ∃ N, Trace w C B (divisionArithFrame f n) p M 6 q N ∧
      N (ar (ptr 22)) = f ∧ N (ar (len 22)) = n ∧ N (ar 112) = f + n ∧
      N (ar 310) = n := by
  let W := divisionArithFrame f n
  let R := M.update (ar (ptr 22)) f
  let S := R.update (ar (len 22)) n
  have ht0 : Trace w C B W p M 2 (p + 2) R := by
    simpa only [hf, mov_length] using mov_trace w p _ B (ptr 22) 112 C (Block.codeAt_left hc) W M
      (divisionArithFrame_register _ _ _ (by simp)) (divisionScratch_bound hB (by decide)) hm ho
  have hc1 := Block.codeAt_right (a := mov (ptr 22) 112) hc
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
  have ht1 : Trace w C B W (p + 2) R 2 (p + 2 + 2) S := by
    simpa only [S, R, Finsupp.update_apply, ar_eq_ar, ptr, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceEqDiff, ↓reduceIte, hn, mov_length] using mov_trace w _ _ B (len 22) 310 C
        (Block.codeAt_left hc1) W R (divisionArithFrame_register _ _ _ (by simp))
        (divisionScratch_bound hB (by decide)) (ht0.bound hm) hRo
  have hSo : S oneReg = 1 := by simp [S, Finsupp.update_apply, one_ne_ar, hRo]
  have hSf : S (ar 112) = f := by simp [S, R, Finsupp.update_apply, ar_eq_ar, ptr, len, hf]
  have hSn : S (ar 310) = n := by simp [S, R, Finsupp.update_apply, ar_eq_ar, ptr, len, hn]
  have ht2 := add_trace w _ q B 112 112 310 C (Block.codeAt_right hc1) W S
    (divisionArithFrame_register _ _ _ (by simp)) (divisionScratch_bound hB (by omega)) (ht1.bound (ht0.bound hm)) hSo
    (by rw [hSf, hSn]; exact hw)
  refine ⟨_, (ht0.trans ht1).trans ht2, ?_, ?_, ?_, ?_⟩
  all_goals simp [S, R, Finsupp.update_apply, ar_eq_ar, ptr, len, hf, hn]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
