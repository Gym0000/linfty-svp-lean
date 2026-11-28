import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSelectTrace

/-! The arithmetic kernels only change registers 300 through 314. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionScratch : Finset ℕ := (Finset.Icc 300 314).image ar

theorem divisionScratch_mem {j : ℕ} (hj : 300 ≤ j ∧ j ≤ 314) : ar j ∈ divisionScratch :=
  Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr hj, rfl⟩

theorem divisionScratch_off_register {j : ℕ} (hj : j < 300 ∨ 314 < j) :
    ar j ∉ divisionScratch := by
  rintro h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  have := Finset.mem_Icc.mp hi
  have := (ar_eq_ar i j).mp he
  omega

theorem divisionScratch_off_one : oneReg ∉ divisionScratch := by
  rintro h
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
  exact one_ne_ar i he.symm

theorem divisionScratch_off_lane (r i : ℕ) (hr : r < 2) : laneAddr r i ∉ divisionScratch := by
  rintro h
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
  exact ar_ne_lane j r i hr he

theorem divisionScratch_bound {B j : ℕ} (hB : ar 344 < B) (hj : j ≤ 344) : ar j < B :=
  digitScratch_bound hB hj

theorem division_maxLength_trace (w p q B r x y : ℕ) (C : Program)
    (hc : CallCodeAt C p ((maxLength r x y).code p q)) (M : Memory)
    (hr : 310 ≤ r ∧ r ≤ 314) (hx : x < 50) (hy : y < 50)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1)
    (hB : ar 344 < B) :
    ∃ N, Trace w C B divisionScratch p M 7 q N ∧
      N (ar r) = max (M (ar (len x))) (M (ar (len y))) := by
  have ht0 := mov_trace w p _ B r (len x) C (Block.codeAt_left hc) divisionScratch M
    (divisionScratch_mem (by omega)) (divisionScratch_bound hB (by omega)) hm ho
  let R := M.update (ar r) (M (ar (len x)))
  have hRo : R oneReg = 1 := (ht0.outside _ divisionScratch_off_one).trans ho
  have hcTail := Block.codeAt_right (a := mov r (len x)) hc
  have ht1 := less_trace w _ _ B 301 (len x) (len y) C (Block.codeAt_left hcTail)
    divisionScratch R (divisionScratch_mem (by omega)) (divisionScratch_bound hB (by omega)) (ht0.bound hm) hRo
  let S := R.update (ar 301) (if R (ar (len x)) < R (ar (len y)) then 1 else 0)
  have ht2 := branch_mov_trace w _ q B (ar 301) r (len y) C (Block.codeAt_right hcTail)
    divisionScratch S (divisionScratch_mem (by omega)) (divisionScratch_bound hB (by omega))
    (ht1.bound (ht0.bound hm)) ((ht1.outside _ divisionScratch_off_one).trans hRo)
  refine ⟨_, (ht0.trans ht1).trans ht2, ?_⟩
  have hne : len x ≠ r ∧ len y ≠ r ∧ len x ≠ 301 ∧ len y ≠ 301 := by dsimp [len]; omega
  by_cases hl : M (ar (len x)) < M (ar (len y))
  · simp [S, R, Finsupp.update_apply, ar_eq_ar, hne, hl, Nat.max_eq_right hl.le]
  · simp [S, R, Finsupp.update_apply, ar_eq_ar, hne, hl, show r ≠ 301 by omega,
      Nat.max_eq_left (by omega : M (ar (len y)) ≤ M (ar (len x)))]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
