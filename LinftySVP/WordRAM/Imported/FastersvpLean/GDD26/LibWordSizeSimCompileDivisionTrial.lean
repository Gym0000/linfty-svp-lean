import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionFrame

/-! Consume one dividend digit and construct the next physical trial remainder. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionTrialCode : Block := dec 340 ⋙ getDigit 342 0 340 ⋙ shiftIn 20 342 21
def divisionBody : Block := divisionTrialCode ⋙ divisionReduce ⋙ add 344 (ptr 2) 340 ⋙ store 344 1 343
def divisionLoop : Block := loop (mov 341 340) divisionBody (ar 341)

theorem division_trial_trace (w p q B vx vy f F g vr i : ℕ) (C : Program)
    (hc : CallCodeAt C p (divisionTrialCode.code p q)) (xs ys rs zs : List Bool) (M : Memory)
    (hdata : DivisionData xs ys vx vy f M) (hi : M (ar 340) = i + 1)
    (hrp : M (ar (ptr 20)) = vr) (hrn : M (ar (len 20)) = rs.length) (hrd : DigitsAt 1 rs vr M)
    (hrr : vr + rs.length ≤ g) (hf : M (ar 112) = g) (hzd : DigitsAt 1 zs f M)
    (hz : f + zs.length ≤ g) (hx : vx + xs.length ≤ f) (hy : vy + ys.length ≤ f)
    (hgf : f ≤ g) (hroom : g + (rs.length + 1) ≤ F) (hw : F < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * F ≤ B) :
    let ts := normalizeDigits ((xs[i]?.getD false) :: rs)
    ∃ nt N, nt ≤ 27 * rs.length + 58 ∧ Trace w C B (divisionLoopFrame f F) p M nt q N ∧
      DivisionData xs ys vx vy f N ∧ N (ar 340) = i ∧
      N (ar (ptr 21)) = g ∧ N (ar (len 21)) = ts.length ∧ N (ar 112) = g + (rs.length + 1) ∧
      DigitsAt 1 ts g N ∧ DigitsAt 1 zs f N := by
  let W := divisionLoopFrame f F
  have ht0 := dec_trace w p _ B 340 C (Block.codeAt_left hc) W M
    (divisionLoopFrame_scratch _ _ (digitScratch_mem (by omega))) (digitScratch_bound hB (by omega)) hm hdata.one
  simp only [hi, Nat.add_sub_cancel] at ht0
  let R := M.update (ar 340) i
  have hRdata := hdata.frame hx hy ht0.outside
  have hc1 := Block.codeAt_right (a := dec 340) hc
  obtain ⟨nd, S, hnd, ht1, hSb⟩ := getDigit_wide_trace w _ _ B 342 0 340 vx i C (Block.codeAt_left hc1)
    xs R (by decide) (by omega) (by omega) hRdata.leftPtr hRdata.leftLen (by simp [R]) hRdata.leftDigits hRdata.one
    (by omega) (ht0.bound hm) hB
  have ht1' := ht1.weaken (show getDigitFrame 342 ⊆ W from by
    intro a ha
    simp only [getDigitFrame, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact divisionLoopFrame_scratch _ _ (digitScratch_mem (by omega)))
  have hSdata := hRdata.frame hx hy ht1'.outside
  have hSi : S (ar 340) = i := (ht1.outside _ (getDigitFrame_off_register (by omega))).trans (by simp [R])
  have hSp : S (ar (ptr 20)) = vr := (ht1.outside _ (getDigitFrame_off_register (by decide))).trans (by
    simpa only [R, Finsupp.update_apply, ar_eq_ar, show ptr 20 ≠ 340 by decide, ite_false] using hrp)
  have hSn : S (ar (len 20)) = rs.length := (ht1.outside _ (getDigitFrame_off_register (by decide))).trans (by
    simpa only [R, Finsupp.update_apply, ar_eq_ar, show len 20 ≠ 340 by decide, ite_false] using hrn)
  have hSf : S (ar 112) = g := (ht1.outside _ (getDigitFrame_off_register (by decide))).trans (by
    simpa [R, Finsupp.update_apply, ar_eq_ar] using hf)
  have hSrs : DigitsAt 1 rs vr S := by
    intro k hk
    rw [ht1.outside _ (getDigitFrame_off_lane _ _ _ (by decide))]
    simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hrd k hk
  have hSz : DigitsAt 1 zs f S := by
    intro k hk
    rw [ht1.outside _ (getDigitFrame_off_lane _ _ _ (by decide))]
    simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hzd k hk
  obtain ⟨ns, N, hns, ht2, hNp, hNn, hNf, hNd⟩ := shift_trace w _ q B vr g (xs[i]?.getD false) C
    (Block.codeAt_right (a := getDigit 342 0 340) hc1) rs S hSp hSn hSrs hrr hSf hSb hSdata.one
    (by omega) (ht1.bound (ht0.bound hm)) hB (by omega)
  have ht2' := ht2.weaken (divisionLoopFrame_shift hgf hroom)
  refine ⟨2 + nd + ns, N, by omega, (ht0.trans ht1').trans ht2',
    hSdata.frame hx hy ht2'.outside,
    (ht2.outside _ (shiftFrame_off_register (by decide))).trans hSi, hNp, hNn, hNf, hNd, ?_⟩
  intro k hk
  rw [ht2.outside _ (shiftFrame_off_below (by omega))]
  exact hSz k hk

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
