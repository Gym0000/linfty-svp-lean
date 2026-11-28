import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileScalar

/-! Out-of-range operand digits are read as zero without touching the array. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def getDigitFrame (d : ℕ) : Finset ℕ := {ar 303, ar 304, ar d}

theorem getDigitFrame_off_one (d : ℕ) : oneReg ∉ getDigitFrame d := by
  simp [getDigitFrame, one_ne_ar]

theorem getDigitFrame_off_lane (d r i : ℕ) (hr : r < 2) :
    laneAddr r i ∉ getDigitFrame d := by
  simp [getDigitFrame, (ar_ne_lane _ r i hr).symm]

theorem getDigitFrame_off_register {d j : ℕ} (hj : j ≠ 303 ∧ j ≠ 304 ∧ j ≠ d) :
    ar j ∉ getDigitFrame d := by simpa [getDigitFrame, ar_eq_ar] using hj

theorem getDigit_wide_trace (w p q B d slot index vp i : ℕ) (C : Program)
    (hc : CallCodeAt C p ((getDigit d slot index).code p q)) (xs : List Bool) (M : Memory)
    (hslot : slot < 50) (hd : 305 ≤ d ∧ d ≤ 344) (hindex : 310 ≤ index ∧ index ≤ 344)
    (hp : M (ar (ptr slot)) = vp) (hn : M (ar (len slot)) = xs.length)
    (hi : M (ar index) = i) (hxs : DigitsAt 1 xs vp M) (ho : M oneReg = 1)
    (hw : vp + xs.length < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    ∃ n N, n ≤ 7 ∧ Trace w C B (getDigitFrame d) p M n q N ∧
      N (ar d) = digit (xs[i]?.getD false) := by
  let R := M.update (ar 304) (if i < xs.length then 1 else 0)
  have ht0 : Trace w C B (getDigitFrame d) p M 2 (p + 2) R := by
    simpa only [hi, hn, less_length] using less_trace w p _ B 304 index (len slot) C
      (Block.codeAt_left hc) (getDigitFrame d) M (by simp [getDigitFrame])
      (digitScratch_bound hB (by omega)) hm ho
  have hRo : R oneReg = 1 := (ht0.outside _ (getDigitFrame_off_one d)).trans ho
  have hcb := Block.codeAt_right (a := less 304 index (len slot)) hc
  by_cases hit : i < xs.length
  · let S := R.update (ar 303) (vp + i)
    let N := S.update (ar d) (digit xs[i])
    have hca := Block.branch_yes_codeAt hcb
    have hRp : R (ar (ptr slot)) = vp := by
      simp [R, Finsupp.update_apply, ar_eq_ar, hp, show ptr slot ≠ 304 by dsimp [ptr]; omega]
    have hRi : R (ar index) = i := by simp [R, Finsupp.update_apply, ar_eq_ar, hi, show index ≠ 304 by omega]
    have ht1 : Trace w C B (getDigitFrame d) (p + 2 + 2) R 2 (p + 2 + 2 + 2) S := by
      simpa only [hRp, hRi, less_length, add_length] using add_trace w _ _ B 303 (ptr slot) index C
        (Block.codeAt_left hca) (getDigitFrame d) R (by simp [getDigitFrame])
        (digitScratch_bound hB (by omega)) (ht0.bound hm) hRo (by rw [hRp, hRi]; omega)
    have hSd : S (laneAddr 1 (vp + i)) = digit xs[i] := by
      rw [ht1.outside _ (getDigitFrame_off_lane d 1 _ (by decide)),
        ht0.outside _ (getDigitFrame_off_lane d 1 _ (by decide))]
      exact hxs i hit
    have ht2 : Trace w C B (getDigitFrame d) (p + 2 + 2 + 2) S 2 q N :=
      raw_single_trace w _ _ B C _ _ (Block.codeAt_right hca) _ S N (by simp [Ordinary])
        (by change (_, S.update (ar d) (S (laneAddr 1 (S (ar 303))))) = (_, N)
            rw [show S (ar 303) = vp + i by simp [S], hSd])
        (usedCells_update_le _ _ _ _ (ht1.bound (ht0.bound hm)) (digitScratch_bound hB (by omega)))
        (outside_update _ _ _ _ (by simp [getDigitFrame]))
        (by simp [N, Finsupp.update_apply, one_ne_ar, (ht1.outside _ (getDigitFrame_off_one d)).trans hRo])
    exact ⟨7, N, le_rfl, ht0.trans (Block.branch_yes_trace hcb
      (show R (ar 304) ≠ 0 by simp [R, hit]) (ht0.bound hm) (ht1.trans ht2)),
      by simp [N, List.getElem?_eq_getElem hit]⟩
  · exact ⟨6, R.update (ar d) 0, by omega, ht0.trans (Block.branch_no_trace hcb
      (show R (ar 304) = 0 by simp [R, hit]) hRo (ht0.bound hm)
      (set_trace w _ q B d 0 C (Block.branch_no_codeAt hcb) (getDigitFrame d) R
        (by simp [getDigitFrame]) (digitScratch_bound hB (by omega)) (ht0.bound hm) hRo (by positivity))),
      by simp [R, List.getElem?_eq_none (by omega : xs.length ≤ i), digit]⟩

theorem getDigit_trace (w p q B d slot index vp i : ℕ) (C : Program)
    (hc : CallCodeAt C p ((getDigit d slot index).code p q)) (xs : List Bool) (M : Memory)
    (hslot : slot < 50) (hd : 305 ≤ d ∧ d ≤ 306) (hindex : 310 ≤ index ∧ index ≤ 344)
    (hp : M (ar (ptr slot)) = vp) (hn : M (ar (len slot)) = xs.length)
    (hi : M (ar index) = i) (hxs : DigitsAt 1 xs vp M) (ho : M oneReg = 1)
    (hw : vp + xs.length < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    ∃ n N, n ≤ 7 ∧ Trace w C B (getDigitFrame d) p M n q N ∧
      N (ar d) = digit (xs[i]?.getD false) :=
  getDigit_wide_trace w p q B d slot index vp i C hc xs M hslot ⟨hd.1, by omega⟩ hindex hp hn hi hxs ho hw hm hB

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
