import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileRegister

/-! Register operations used in digit loops, with their continuation costs. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

@[simp] theorem less_length (d a b : ℕ) : (less d a b).length = 2 := rfl
@[simp] theorem add_length (d a b : ℕ) : (add d a b).length = 2 := rfl
@[simp] theorem load_length (d p lane : ℕ) : (load d p lane).length = 2 := rfl

theorem less_trace (w p q B d a b : ℕ) (C : Program)
    (hc : CallCodeAt C p ((less d a b).code p q)) (W : Finset ℕ) (M : Memory)
    (hd : ar d ∈ W) (hb : ar d < B) (hm : usedCells M ≤ B) (ho : M oneReg = 1) :
    Trace w C B W p M 2 q (M.update (ar d) (if M (ar a) < M (ar b) then 1 else 0)) := by
  apply raw_single_trace w p q B C _ _ hc W M _ (by simp [Ordinary])
  · rfl
  · exact usedCells_update_le _ _ _ _ hm hb
  · exact outside_update _ _ _ _ hd
  · simp [Finsupp.update_apply, one_ne_ar, ho]

theorem add_trace (w p q B d a b : ℕ) (C : Program)
    (hc : CallCodeAt C p ((add d a b).code p q)) (W : Finset ℕ) (M : Memory)
    (hd : ar d ∈ W) (hb : ar d < B) (hm : usedCells M ≤ B) (ho : M oneReg = 1)
    (hw : M (ar a) + M (ar b) < 2 ^ w) :
    Trace w C B W p M 2 q (M.update (ar d) (M (ar a) + M (ar b))) := by
  apply raw_single_trace w p q B C _ _ hc W M _ (by simp [Ordinary])
  · simp only [Instr.exec, Nat.mod_eq_of_lt hw]
  · exact usedCells_update_le _ _ _ _ hm hb
  · exact outside_update _ _ _ _ hd
  · simp [Finsupp.update_apply, one_ne_ar, ho]

theorem dec_trace (w p q B d : ℕ) (C : Program)
    (hc : CallCodeAt C p ((dec d).code p q)) (W : Finset ℕ) (M : Memory)
    (hd : ar d ∈ W) (hb : ar d < B) (hm : usedCells M ≤ B) (ho : M oneReg = 1) :
    Trace w C B W p M 2 q (M.update (ar d) (M (ar d) - 1)) := by
  apply raw_single_trace w p q B C _ _ hc W M _ (by simp [Ordinary])
  · simp only [Instr.exec, ho]
  · exact usedCells_update_le _ _ _ _ hm hb
  · exact outside_update _ _ _ _ hd
  · simp [Finsupp.update_apply, one_ne_ar, ho]

def digitScratch : Finset ℕ := (Finset.Icc 300 344).image ar

theorem digitScratch_mem {j : ℕ} (hj : 300 ≤ j ∧ j ≤ 344) : ar j ∈ digitScratch :=
  Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr hj, rfl⟩

theorem digitScratch_off_register {j : ℕ} (hj : j < 300 ∨ 344 < j) :
    ar j ∉ digitScratch := by
  rintro h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  have := Finset.mem_Icc.mp hi
  have := (ar_eq_ar i j).mp he
  omega

theorem digitScratch_off_one : oneReg ∉ digitScratch := by
  rintro h
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
  exact one_ne_ar i he.symm

theorem digitScratch_off_lane (r i : ℕ) (hr : r < 2) : laneAddr r i ∉ digitScratch := by
  rintro h
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
  exact ar_ne_lane j r i hr he

theorem digitScratch_bound {B j : ℕ} (hB : ar 344 < B) (hj : j ≤ 344) : ar j < B := by
  dsimp [ar, laneAddr] at hB ⊢; omega

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
