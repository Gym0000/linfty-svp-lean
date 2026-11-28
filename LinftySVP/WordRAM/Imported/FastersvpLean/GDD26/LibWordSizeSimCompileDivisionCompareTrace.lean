import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionScratch
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionCompareLoop
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSetList
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileReadPair

/-! The complete operand comparison, including initialization and loop exit. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_compare_trace (w p q B vp vq : ℕ) (C : Program)
    (hc : CallCodeAt C p ((compare 21 1).code p q)) (xs ys : List Bool) (M : Memory)
    (hp : M (ar (ptr 21)) = vp) (hn : M (ar (len 21)) = xs.length)
    (hxs : DigitsAt 1 xs vp M) (hqp : M (ar (ptr 1)) = vq)
    (hqn : M (ar (len 1)) = ys.length) (hys : DigitsAt 1 ys vq M)
    (ho : M oneReg = 1) (hwx : vp + xs.length < 2 ^ w) (hwy : vq + ys.length < 2 ^ w)
    (hwn : max xs.length ys.length < 2 ^ w) (hw : 1 < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    ∃ n N, n ≤ 28 * max xs.length ys.length + 15 ∧
      Trace w C B divisionScratch p M n q N ∧
      N (ar 314) = if bitsToNat xs < bitsToNat ys then 1 else 0 := by
  let tail := loop (less 313 311 310) divisionCompareBody (ar 313)
  let values : List (ℕ × ℕ) := [(311, 0), (314, 0)]
  have hc' : CallCodeAt C p ((maxLength 310 21 1 ⋙ setsThen values tail).code p q) := by
    simpa only [compare, values, setsThen, tail, divisionCompareBody, compareUpdate, Block.loop,
      Block.seq, List.append_assoc, Nat.add_assoc] using hc
  obtain ⟨R, ht0, hRn⟩ := division_maxLength_trace w p _ B 310 21 1 C (Block.codeAt_left hc') M
    (by omega) (by decide) (by decide) hm ho hB
  have hcTail := Block.codeAt_right (a := maxLength 310 21 1) hc'
  have ht1 := setsThen_trace w _ q B C values tail hcTail divisionScratch R (by
    intro e he
    simp only [values, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals exact ⟨divisionScratch_mem (by omega), divisionScratch_bound hB (by omega), by positivity⟩)
    (ht0.bound hm) ((ht0.outside _ divisionScratch_off_one).trans ho)
  let S := setMemory R values
  have htPre := ht0.trans ht1
  have hdata : DivisionCompareData xs ys vp vq (max xs.length ys.length) S := by
    have hreg (j : ℕ) (hj : j < 300) : S (ar j) = M (ar j) :=
      htPre.outside _ (divisionScratch_off_register (by omega))
    refine ⟨(hreg _ (by decide)).trans hp, (hreg _ (by decide)).trans hn, ?_,
      (hreg _ (by decide)).trans hqp, (hreg _ (by decide)).trans hqn, ?_,
      (htPre.outside _ divisionScratch_off_one).trans ho, ?_⟩
    · intro i hi; rw [htPre.outside _ (divisionScratch_off_lane 1 _ (by decide))]; exact hxs i hi
    · intro i hi; rw [htPre.outside _ (divisionScratch_off_lane 1 _ (by decide))]; exact hys i hi
    · simpa [S, values, setMemory, Finsupp.update_apply, ar_eq_ar, hn, hqn] using hRn
  obtain ⟨nl, N, hnl, ht2, hN⟩ := division_compare_loop_trace w _ q B vp vq (max xs.length ys.length) C
    (setsThen_codeAt values tail hcTail) xs ys (le_max_left ..) (le_max_right ..) hwx hwy hwn hw hB
    (max xs.length ys.length) 0 S (by omega) hdata
    (by simp [S, values, setMemory, Finsupp.update_apply, ar_eq_ar])
    (by simp [S, values, setMemory, Finsupp.update_apply, bitsToNat]) (htPre.bound hm)
  refine ⟨11 + nl, N, by omega, ?_, hN⟩
  have hsub : compareFrame ⊆ divisionScratch := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    apply divisionScratch_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact htPre.trans (ht2.weaken hsub)

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
