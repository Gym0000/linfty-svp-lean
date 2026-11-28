import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLongFrame
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionReduce
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileShiftTrace

/-! A division loop changes its temporary descriptors, scratch, and fresh arrays. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionLoopFrame (f F : ℕ) : Finset ℕ := digitScratch ∪
  {ar 112, ar (ptr 20), ar (len 20), ar (ptr 21), ar (len 21), ar (ptr 22), ar (len 22)} ∪
  (Finset.Ico f F).image (laneAddr 1)

theorem divisionLoopFrame_scratch (f F : ℕ) : digitScratch ⊆ divisionLoopFrame f F :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
theorem divisionLoopFrame_register (f F j : ℕ)
    (hj : j = 112 ∨ j = ptr 20 ∨ j = len 20 ∨ j = ptr 21 ∨ j = len 21 ∨ j = ptr 22 ∨ j = len 22) :
    ar j ∈ divisionLoopFrame f F := Finset.mem_union_left _ (Finset.mem_union_right _ (by
      simpa only [Finset.mem_insert, Finset.mem_singleton, ar_eq_ar] using hj))
theorem divisionLoopFrame_data {f F i : ℕ} (hi : f ≤ i ∧ i < F) : laneAddr 1 i ∈ divisionLoopFrame f F :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr hi, rfl⟩)
theorem divisionLoopFrame_off_register {f F j : ℕ}
    (hj : j < 300 ∧ j ≠ 112 ∧ j ≠ ptr 20 ∧ j ≠ len 20 ∧ j ≠ ptr 21 ∧ j ≠ len 21 ∧ j ≠ ptr 22 ∧ j ≠ len 22) :
    ar j ∉ divisionLoopFrame f F := by
  refine Finset.notMem_union.mpr ⟨Finset.notMem_union.mpr
    ⟨digitScratch_off_register (by omega), ?_⟩, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, ar_eq_ar, not_or]; tauto
  · rintro h
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
    exact ar_ne_lane j 1 i (by decide) he.symm
theorem divisionLoopFrame_off_below {f F i : ℕ} (hi : i < f) : laneAddr 1 i ∉ divisionLoopFrame f F := by
  refine Finset.notMem_union.mpr ⟨Finset.notMem_union.mpr
    ⟨digitScratch_off_lane _ _ (by decide), by simp [(ar_ne_lane _ 1 i (by decide)).symm]⟩, ?_⟩
  rintro h
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
  have := Finset.mem_Ico.mp hj
  dsimp [laneAddr] at he; omega
theorem divisionLoopFrame_off_one (f F : ℕ) : oneReg ∉ divisionLoopFrame f F := by
  refine Finset.notMem_union.mpr ⟨Finset.notMem_union.mpr ⟨digitScratch_off_one, by simp [one_ne_ar]⟩, ?_⟩
  rintro h
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
  dsimp [oneReg, laneAddr] at he; omega

theorem divisionLoopFrame_sub_long (f n : ℕ) :
    divisionLoopFrame f (f + longAllocation n) ⊆ longFrame f n := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (arithFrame_register _ _ _ (by simp))
      all_goals exact Finset.mem_union_right _ (by simp)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_data (Finset.mem_Ico.mp hi))))

theorem divisionLoopFrame_literal {f F g m s : ℕ} (hs : s = 20 ∨ s = 21 ∨ s = 22)
    (hg : f ≤ g) (he : g + m ≤ F) : literalFrame s g m ⊆ divisionLoopFrame f F := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp ha with ha | ha
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact divisionLoopFrame_register _ _ _ (by simp)
      · exact divisionLoopFrame_scratch _ _ (digitScratch_mem (by omega))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact divisionLoopFrame_data (by have := Finset.mem_Ico.mp hi; constructor <;> omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals rcases hs with rfl | rfl | rfl <;> exact divisionLoopFrame_register _ _ _ (by simp)

theorem divisionLoopFrame_shift {f F g m : ℕ} (hg : f ≤ g) (he : g + (m + 1) ≤ F) :
    shiftFrame g m ⊆ divisionLoopFrame f F := by
  apply Finset.union_subset (divisionLoopFrame_literal (by simp) hg he)
  intro a ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  exact divisionLoopFrame_scratch _ _ (digitScratch_mem (by have := Finset.mem_Icc.mp hj; omega))

theorem divisionLoopFrame_reduce {f F g m : ℕ} (hg : f ≤ g) (he : g + m ≤ F) :
    divisionReduceFrame g m ⊆ divisionLoopFrame f F := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp ha with ha | ha
    · exact divisionLoopFrame_literal (by simp) hg he ha
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      exact divisionLoopFrame_scratch _ _ (digitScratch_mem (by have := Finset.mem_Icc.mp hj; omega))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact divisionLoopFrame_register _ _ _ (by simp)
    · exact divisionLoopFrame_register _ _ _ (by simp)
    · exact divisionLoopFrame_scratch _ _ (digitScratch_mem (by omega))

structure DivisionData (xs ys : List Bool) (vx vy f : ℕ) (M : Memory) : Prop where
  leftPtr : M (ar (ptr 0)) = vx
  leftLen : M (ar (len 0)) = xs.length
  leftDigits : DigitsAt 1 xs vx M
  rightPtr : M (ar (ptr 1)) = vy
  rightLen : M (ar (len 1)) = ys.length
  rightDigits : DigitsAt 1 ys vy M
  outPtr : M (ar (ptr 2)) = f
  outLen : M (ar (len 2)) = xs.length
  one : M oneReg = 1
  two : M (ar 137) = 2

theorem DivisionData.frame {xs ys vx vy f F M N} (h : DivisionData xs ys vx vy f M)
    (hx : vx + xs.length ≤ f) (hy : vy + ys.length ≤ f)
    (hf : Outside (divisionLoopFrame f F) M N) : DivisionData xs ys vx vy f N := by
  have hr (j : ℕ) (hj : j < 300 ∧ j ≠ 112 ∧ j ≠ ptr 20 ∧ j ≠ len 20 ∧ j ≠ ptr 21 ∧ j ≠ len 21 ∧ j ≠ ptr 22 ∧ j ≠ len 22) :
      N (ar j) = M (ar j) := hf _ (divisionLoopFrame_off_register hj)
  refine ⟨(hr _ (by decide)).trans h.leftPtr, (hr _ (by decide)).trans h.leftLen, ?_,
    (hr _ (by decide)).trans h.rightPtr, (hr _ (by decide)).trans h.rightLen, ?_,
    (hr _ (by decide)).trans h.outPtr, (hr _ (by decide)).trans h.outLen,
    (hf _ (divisionLoopFrame_off_one _ _)).trans h.one, (hr _ (by decide)).trans h.two⟩
  · intro i hi; rw [hf _ (divisionLoopFrame_off_below (by omega))]; exact h.leftDigits i hi
  · intro i hi; rw [hf _ (divisionLoopFrame_off_below (by omega))]; exact h.rightDigits i hi

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
