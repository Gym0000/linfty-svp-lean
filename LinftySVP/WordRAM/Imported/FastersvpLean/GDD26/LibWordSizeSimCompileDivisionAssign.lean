import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionReduceFrame
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileGatherLookup

/-! Choose a remainder descriptor and emit its quotient bit. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionAssignFrame : Finset ℕ := {ar (ptr 20), ar (len 20), ar 343}

theorem division_assign_trace (w p q B slot bit v l : ℕ) (C : Program)
    (hc : CallCodeAt C p ((assign 20 slot ⋙ set 343 bit).code p q)) (M : Memory)
    (hp : M (ar (ptr slot)) = v) (hn : M (ar (len slot)) = l)
    (ho : M oneReg = 1) (hb : bit < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    ∃ N, Trace w C B divisionAssignFrame p M 6 q N ∧
      N (ar (ptr 20)) = v ∧ N (ar (len 20)) = l ∧ N (ar 343) = bit := by
  have ht0 := assign_trace w p _ B 20 slot C (Block.codeAt_left hc) divisionAssignFrame M
    (by simp [divisionAssignFrame]) (by simp [divisionAssignFrame])
    (digitScratch_bound hB (by decide)) (digitScratch_bound hB (by decide)) hm ho
  rw [hp, hn] at ht0
  let R := (M.update (ar (ptr 20)) v).update (ar (len 20)) l
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
  have ht1 := set_trace w _ q B 343 bit C (Block.codeAt_right hc) divisionAssignFrame R
    (by simp [divisionAssignFrame]) (digitScratch_bound hB (by omega)) (ht0.bound hm) hRo hb
  refine ⟨_, ht0.trans ht1, ?_, ?_, by simp⟩
  all_goals simp [R, Finsupp.update_apply, ar_eq_ar, ptr, len]

theorem divisionAssignFrame_sub (f n : ℕ) : divisionAssignFrame ⊆ divisionReduceFrame f n :=
  Finset.subset_union_right

theorem divisionAssignFrame_off_lane (i : ℕ) : laneAddr 1 i ∉ divisionAssignFrame := by
  simp [divisionAssignFrame, (ar_ne_lane _ 1 i (by decide)).symm]
theorem divisionAssignFrame_off_frontier : ar 112 ∉ divisionAssignFrame := by
  simp [divisionAssignFrame, ar_eq_ar, ptr, len]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
