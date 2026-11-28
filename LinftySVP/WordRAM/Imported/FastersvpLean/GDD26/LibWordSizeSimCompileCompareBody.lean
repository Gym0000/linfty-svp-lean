import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileGetDigit
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileCompareUpdate

/-! One comparison round reads both digits and advances the prefix invariant. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def compareFrame : Finset ℕ := ({303, 304, 305, 306, 307, 311, 313, 314} : Finset ℕ).image ar

theorem compareFrame_off_register {j : ℕ}
    (hj : j ∉ ({303, 304, 305, 306, 307, 311, 313, 314} : Finset ℕ)) : ar j ∉ compareFrame := by
  rintro h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  exact hj ((ar_eq_ar i j).mp he ▸ hi)

theorem compareFrame_off_lane (r i : ℕ) (hr : r < 2) : laneAddr r i ∉ compareFrame := by
  rintro h
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
  exact ar_ne_lane j r i hr he

theorem compareFrame_off_one : oneReg ∉ compareFrame := by
  rintro h
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
  exact one_ne_ar j he.symm

structure CompareData (xs ys : List Bool) (vp vq n : ℕ) (M : Memory) : Prop where
  leftPtr : M (ar (ptr 0)) = vp
  leftLen : M (ar (len 0)) = xs.length
  leftDigits : DigitsAt 1 xs vp M
  rightPtr : M (ar (ptr 1)) = vq
  rightLen : M (ar (len 1)) = ys.length
  rightDigits : DigitsAt 1 ys vq M
  one : M oneReg = 1
  limit : M (ar 310) = n

theorem getDigitFrame_sub_compare (d : ℕ) (hd : d = 305 ∨ d = 306) :
    getDigitFrame d ⊆ compareFrame := by
  rcases hd with rfl | rfl <;> intro a ha
  all_goals
    simp only [getDigitFrame, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [compareFrame]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
