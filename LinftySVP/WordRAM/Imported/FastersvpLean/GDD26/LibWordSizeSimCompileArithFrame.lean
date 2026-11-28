import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithDigits
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileCompareBody

/-! The arithmetic loop writes scratch registers and its fresh output interval. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def arithRegs : Finset ℕ := {303, 304, 305, 306, 307, 308, 309, 311, 312, 313}
def arithLoopFrame (f n : ℕ) : Finset ℕ :=
  arithRegs.image ar ∪ (Finset.Ico f (f + n)).image (laneAddr 1)

theorem arithLoopFrame_register (f n j : ℕ) (hj : j ∈ arithRegs) : ar j ∈ arithLoopFrame f n :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)

theorem arithLoopFrame_data {f n i : ℕ} (hi : i < n) : laneAddr 1 (f + i) ∈ arithLoopFrame f n :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f + i, Finset.mem_Ico.mpr (by omega), rfl⟩)

theorem arithLoopFrame_off_register {f n j : ℕ} (hj : j ∉ arithRegs) : ar j ∉ arithLoopFrame f n := by
  simp only [arithLoopFrame, Finset.mem_union, Finset.mem_image, not_or]
  constructor
  · rintro ⟨i, hi, he⟩; exact hj ((ar_eq_ar i j).mp he ▸ hi)
  · rintro ⟨i, _, he⟩; exact ar_ne_lane j 1 i (by decide) he.symm

theorem arithLoopFrame_off_one (f n : ℕ) : oneReg ∉ arithLoopFrame f n := by
  simp only [arithLoopFrame, Finset.mem_union, Finset.mem_image, not_or]
  constructor
  · rintro ⟨i, _, he⟩; exact one_ne_ar i he.symm
  · rintro ⟨i, _, he⟩; dsimp [oneReg, laneAddr] at he; omega

theorem arithLoopFrame_off_below {f n i : ℕ} (hi : i < f) : laneAddr 1 i ∉ arithLoopFrame f n := by
  simp only [arithLoopFrame, Finset.mem_union, Finset.mem_image, not_or]
  constructor
  · rintro ⟨j, _, he⟩; exact ar_ne_lane j 1 i (by decide) he
  · rintro ⟨j, hj, he⟩; have := Finset.mem_Ico.mp hj; dsimp [laneAddr] at he; omega

structure ArithData (xs ys : List Bool) (vp vq f n : ℕ) (M : Memory) : Prop extends
    CompareData xs ys vp vq n M where
  two : M (ar 137) = 2
  outPtr : M (ar (ptr 2)) = f

theorem ArithData.frame {xs ys vp vq f n M N} (h : ArithData xs ys vp vq f n M)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f)
    (hf : Outside (arithLoopFrame f n) M N) : ArithData xs ys vp vq f n N := by
  have hreg (j : ℕ) (hj : j ∉ arithRegs) : N (ar j) = M (ar j) :=
    hf _ (arithLoopFrame_off_register hj)
  refine ⟨⟨(hreg _ (by decide)).trans h.leftPtr, (hreg _ (by decide)).trans h.leftLen, ?_,
    (hreg _ (by decide)).trans h.rightPtr, (hreg _ (by decide)).trans h.rightLen, ?_,
    (hf _ (arithLoopFrame_off_one f n)).trans h.one, (hreg _ (by decide)).trans h.limit⟩,
    (hreg _ (by decide)).trans h.two, (hreg _ (by decide)).trans h.outPtr⟩
  · intro i hi; rw [hf _ (arithLoopFrame_off_below (by omega))]; exact h.leftDigits i hi
  · intro i hi; rw [hf _ (arithLoopFrame_off_below (by omega))]; exact h.rightDigits i hi

def arithBody (s : Bool) : Block := getDigit 305 0 311 ⋙ getDigit 306 1 311 ⋙
  digitStep s ⋙ add 309 (ptr 2) 311 ⋙ store 309 1 308 ⋙ inc 311

theorem getDigitFrame_sub_arith (f n d : ℕ) (hd : d = 305 ∨ d = 306) :
    getDigitFrame d ⊆ arithLoopFrame f n := by
  rcases hd with rfl | rfl <;> intro a ha
  all_goals
    simp only [getDigitFrame, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact arithLoopFrame_register _ _ _ (by decide)

theorem digitStepFrame_sub_arith (f n : ℕ) : digitStepFrame ⊆ arithLoopFrame f n := by
  intro a ha
  simp only [digitStepFrame, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> exact arithLoopFrame_register _ _ _ (by decide)

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
