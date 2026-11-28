import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionAssign

/-! Restoring division's comparison and optional subtraction, with one quotient bit. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_reduce_trace (w p q B vt vy f : ℕ) (C : Program)
    (hc : CallCodeAt C p (divisionReduce.code p q)) (ts ys : List Bool) (M : Memory)
    (hp : M (ar (ptr 21)) = vt) (hn : M (ar (len 21)) = ts.length) (hd : DigitsAt 1 ts vt M)
    (hyp : M (ar (ptr 1)) = vy) (hyn : M (ar (len 1)) = ys.length) (hyd : DigitsAt 1 ys vy M)
    (ht : vt + ts.length ≤ f) (hy : vy + ys.length ≤ f)
    (hf : M (ar 112) = f) (h2 : M (ar 137) = 2) (ho : M oneReg = 1)
    (hcanon : normalizeDigits ts = ts) (htrial : bitsToNat ts < 2 * bitsToNat ys)
    (hw : f + (max ts.length ys.length + 1) < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + (max ts.length ys.length + 1)) ≤ B) :
    let n := max ts.length ys.length + 1
    ∃ nt N v rs, nt ≤ 75 * n + 70 ∧ Trace w C B (divisionReduceFrame f n) p M nt q N ∧
      N (ar (ptr 20)) = v ∧ N (ar (len 20)) = rs.length ∧
      N (ar 343) = (if bitsToNat ts < bitsToNat ys then 0 else 1) ∧
      vt ≤ v ∧
      f ≤ N (ar 112) ∧ N (ar 112) ≤ f + n ∧ DigitsAt 1 rs v N ∧ v + rs.length ≤ N (ar 112) ∧
      normalizeDigits rs = rs ∧ rs.length ≤ ys.length ∧
      bitsToNat rs = (if bitsToNat ts < bitsToNat ys then bitsToNat ts else bitsToNat ts - bitsToNat ys) := by
  let n := max ts.length ys.length + 1
  let W := divisionReduceFrame f n
  obtain ⟨nc, R, hnc, ht0, hRc⟩ := division_compare_trace w p _ B vt vy C (Block.codeAt_left hc) ts ys M
    hp hn hd hyp hyn hyd ho (by omega) (by omega) (by omega) (by omega) hm hB
  have ht0' := ht0.weaken (show divisionScratch ⊆ W from
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  have hRo : R oneReg = 1 := (ht0.outside _ divisionScratch_off_one).trans ho
  have hRp : R (ar (ptr 21)) = vt := (ht0.outside _ (divisionScratch_off_register (by decide))).trans hp
  have hRn : R (ar (len 21)) = ts.length := (ht0.outside _ (divisionScratch_off_register (by decide))).trans hn
  have hRf : R (ar 112) = f := (ht0.outside _ (divisionScratch_off_register (by decide))).trans hf
  have hR2 : R (ar 137) = 2 := (ht0.outside _ (divisionScratch_off_register (by decide))).trans h2
  have hRd : DigitsAt 1 ts vt R := by
    intro i hi; rw [ht0.outside _ (divisionScratch_off_lane _ _ (by decide))]; exact hd i hi
  have hc1 := Block.codeAt_right (a := compare 21 1) hc
  by_cases hl : bitsToNat ts < bitsToNat ys
  · obtain ⟨N, ht1, hNp, hNn, hNb⟩ := division_assign_trace w _ q B 21 0 vt ts.length C
      (Block.branch_yes_codeAt hc1) R hRp hRn hRo (by positivity) (ht0.bound hm) hB
    have hNf : N (ar 112) = f := (ht1.outside _ divisionAssignFrame_off_frontier).trans hRf
    refine ⟨nc + (6 + 1), N, vt, ts, by dsimp [n]; omega,
      ht0'.trans (Block.branch_yes_trace hc1 (by rw [hRc]; simp [hl]) (ht0.bound hm)
        (ht1.weaken (divisionAssignFrame_sub f n))), hNp, hNn, by simpa [hl] using hNb, le_rfl,
      by rw [hNf], by rw [hNf]; omega, ?_, by rw [hNf]; exact ht, hcanon,
      canonical_length_le_of_value_le ts ys hcanon hl.le, by simp [hl]⟩
    intro i hi
    rw [ht1.outside _ (divisionAssignFrame_off_lane _)]
    exact hRd i hi
  · have hRyp : R (ar (ptr 1)) = vy := (ht0.outside _ (divisionScratch_off_register (by decide))).trans hyp
    have hRyn : R (ar (len 1)) = ys.length := (ht0.outside _ (divisionScratch_off_register (by decide))).trans hyn
    have hRyd : DigitsAt 1 ys vy R := by
      intro i hi; rw [ht0.outside _ (divisionScratch_off_lane _ _ (by decide))]; exact hyd i hi
    have hc2 := Block.branch_no_codeAt hc1
    obtain ⟨ns, S, hns, ht1, hSp, hSn, hSf, hSd⟩ := division_sub_trace w _ _ B vt vy f true C
      (Block.codeAt_left hc2) ts ys R hRp hRn hRd hRyp hRyn hRyd ht hy hRf hR2 hRo hw hw4 (ht0.bound hm) hB ha
    let rs := arithResult true ts ys n
    have hSo : S oneReg = 1 := (ht1.outside _ (divisionArithFrame_off_one _ _)).trans hRo
    obtain ⟨N, ht2, hNp, hNn, hNb⟩ := division_assign_trace w _ q B 22 1 f rs.length C
      (Block.codeAt_right (a := addSub true 21 1 22) hc2) S hSp hSn hSo (by omega) (ht1.bound (ht0.bound hm)) hB
    have hNf : N (ar 112) = f + n := (ht2.outside _ divisionAssignFrame_off_frontier).trans hSf
    have hcan : normalizeDigits rs = rs := arithResult_canonical true ts ys n
    have hval : bitsToNat rs = bitsToNat ts - bitsToNat ys := by
      rw [show rs = Sim.truncatedSub ts ys from arithResult_sub ts ys n (by dsimp [n]; omega) (by dsimp [n]; omega)]
      exact Sim.truncatedSub_value ts ys
    have hlen := arithResult_length true ts ys n
    change rs.length ≤ n at hlen
    refine ⟨nc + (ns + 6 + 2), N, f, rs, by dsimp [n] at *; omega,
      ht0'.trans (Block.branch_no_trace hc1 (by rw [hRc]; simp [hl]) hRo (ht0.bound hm)
        ((ht1.weaken Finset.subset_union_left).trans (ht2.weaken (divisionAssignFrame_sub f n)))),
      hNp, hNn, by simpa [hl] using hNb, by omega, by rw [hNf]; omega, by rw [hNf], ?_,
      by rw [hNf]; omega, hcan, canonical_length_le_of_value_le rs ys hcan (by rw [hval]; omega),
      by simpa [hl] using hval⟩
    intro i hi
    rw [ht2.outside _ (divisionAssignFrame_off_lane _)]
    exact hSd i hi

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
