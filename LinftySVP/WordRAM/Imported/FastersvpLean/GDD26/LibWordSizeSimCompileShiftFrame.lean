import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductMath

/-! Frames for shifting the trial remainder into its fresh array. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def shiftCopyBody : Block := add 334 (ptr 20) 332 ⋙ load 335 334 1 ⋙ store 331 1 335 ⋙ inc 331 ⋙ inc 332
def shiftCopy : Block := loop (less 333 332 (len 20)) shiftCopyBody (ar 333)
def shiftSetup : Block := mov 330 (len 20) ⋙ inc 330 ⋙ allocate 21 330 ⋙
  mov 331 (ptr 21) ⋙ store 331 1 342 ⋙ inc 331 ⋙ set 332 0
def shiftCopyFrame (f n : ℕ) : Finset ℕ :=
  ({331, 332, 333, 334, 335} : Finset ℕ).image ar ∪ (Finset.Ico (f + 1) (f + 1 + n)).image (laneAddr 1)
def shiftScratch : Finset ℕ := (Finset.Icc 300 335).image ar
def shiftFrame (f n : ℕ) : Finset ℕ := literalFrame 21 f (n + 1) ∪ shiftScratch

theorem shiftScratch_mem {j : ℕ} (hj : 300 ≤ j ∧ j ≤ 335) : ar j ∈ shiftScratch :=
  Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr hj, rfl⟩
theorem shiftScratch_off_register {j : ℕ} (hj : j < 300 ∨ 335 < j) : ar j ∉ shiftScratch := by
  rintro h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  have := Finset.mem_Icc.mp hi
  have := (ar_eq_ar i j).mp he
  omega
theorem shiftScratch_off_one : oneReg ∉ shiftScratch := by
  rintro h
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
  exact one_ne_ar i he.symm
theorem shiftScratch_off_lane (r i : ℕ) (hr : r < 2) : laneAddr r i ∉ shiftScratch := by
  rintro h
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
  exact ar_ne_lane j r i hr he

theorem shiftCopyFrame_register (f n j : ℕ) (hj : j ∈ ({331, 332, 333, 334, 335} : Finset ℕ)) :
    ar j ∈ shiftCopyFrame f n := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
theorem shiftCopyFrame_data {f n i : ℕ} (hi : i < n) :
    laneAddr 1 (f + 1 + i) ∈ shiftCopyFrame f n :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_Ico.mpr (by omega), rfl⟩)
theorem shiftCopyFrame_off_register {f n j : ℕ} (hj : j < 331 ∨ 335 < j) :
    ar j ∉ shiftCopyFrame f n := by
  refine Finset.notMem_union.mpr ⟨?_, ?_⟩
  · rintro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    have := (ar_eq_ar i j).mp he
    omega
  · rintro h
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
    exact ar_ne_lane j 1 i (by decide) he.symm
theorem shiftCopyFrame_off_one (f n : ℕ) : oneReg ∉ shiftCopyFrame f n := by
  refine Finset.notMem_union.mpr ⟨?_, ?_⟩
  · rintro h
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
    exact one_ne_ar i he.symm
  · rintro h
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
    dsimp [oneReg, laneAddr] at he; omega
theorem shiftCopyFrame_off_below {f n i : ℕ} (hi : i ≤ f) : laneAddr 1 i ∉ shiftCopyFrame f n := by
  refine Finset.notMem_union.mpr ⟨?_, ?_⟩
  · rintro h
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
    exact ar_ne_lane j 1 i (by decide) he
  · rintro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    have := Finset.mem_Ico.mp hj
    dsimp [laneAddr] at he; omega
theorem shiftFrame_off_register {f n j : ℕ}
    (hj : j ≠ 112 ∧ j ≠ ptr 21 ∧ j ≠ len 21 ∧ (j < 300 ∨ 335 < j)) : ar j ∉ shiftFrame f n :=
  Finset.notMem_union.mpr ⟨literalFrame_off_register _ _ _ _ (by dsimp [ptr, len] at hj ⊢; omega),
    shiftScratch_off_register hj.2.2.2⟩
theorem shiftFrame_off_one (f n : ℕ) : oneReg ∉ shiftFrame f n :=
  Finset.notMem_union.mpr ⟨literalFrame_off_one _ _ _, shiftScratch_off_one⟩
theorem shiftFrame_off_below {f n i : ℕ} (hi : i < f) : laneAddr 1 i ∉ shiftFrame f n :=
  Finset.notMem_union.mpr ⟨literalFrame_off_below hi, shiftScratch_off_lane _ _ (by decide)⟩
theorem shiftCopyFrame_sub (f n : ℕ) : shiftCopyFrame f n ⊆ shiftFrame f n := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_union_right _ (shiftScratch_mem ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_data (by
      have := Finset.mem_Ico.mp hi; constructor <;> omega)))

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
