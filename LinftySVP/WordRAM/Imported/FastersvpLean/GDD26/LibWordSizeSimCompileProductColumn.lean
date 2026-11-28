import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductMath

/-! One physical column updates exactly one digit of the product array. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem digits_set_update (xs : List Bool) (f i : ℕ) (b : Bool) (M : Memory)
    (hd : DigitsAt 1 xs f M) :
    DigitsAt 1 (xs.set i b) f (M.update (laneAddr 1 (f + i)) (digit b)) := by
  intro j hj
  have hj' : j < xs.length := by simpa using hj
  by_cases he : j = i
  · subst j; simp [Finsupp.update_apply, List.getElem_set_self]
  · have hne : laneAddr 1 (f + j) ≠ laneAddr 1 (f + i) := by dsimp [laneAddr]; omega
    simpa [Finsupp.update_apply, hne, List.getElem_set_ne (Ne.symm he)] using hd j hj'

theorem product_column_trace (w p q B vp vq f n i j carry : ℕ) (C : Program)
    (hc : CallCodeAt C p (productColumn.code p q)) (xs ys zs : List Bool) (M : Memory)
    (hdata : ProductData xs ys vp vq f M) (hz : zs.length = n)
    (hi : M (ar 320) = i) (hj : M (ar 323) = j)
    (hbit : M (ar 322) = digit (xs[i]?.getD false)) (hcarry : M (ar 324) = carry)
    (hc1 : carry ≤ 1) (hd : DigitsAt 1 zs f M)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f)
    (hjn : j < ys.length) (hij : i + j < n)
    (hw : f + n < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + n) ≤ B) :
    let total := digit (xs[i]?.getD false) * digit (ys[j]?.getD false) + digit zs[i + j] + carry
    ∃ nt N, nt ≤ 26 ∧ Trace w C B (productColumnFrame f n) p M nt q N ∧
      N (ar 323) = j + 1 ∧ N (ar 324) = total / 2 ∧
      DigitsAt 1 (zs.set (i + j) (decide (total % 2 = 1))) f N := by
  intro total
  let W := productColumnFrame f n
  obtain ⟨nd, R, hnd, ht0, hRd⟩ := getDigit_wide_trace w p _ B 326 1 323 vq j C
    (Block.codeAt_left hc) ys M (by decide) (by omega) (by omega) hdata.rightPtr hdata.rightLen
    hj hdata.rightDigits hdata.one (by omega) hm hB
  have ht0' := ht0.weaken (show getDigitFrame 326 ⊆ W from by
    intro a ha
    simp only [getDigitFrame, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact productColumnFrame_register _ _ _ (by decide))
  have hRdata := hdata.frame hx hy (ht0'.weaken Finset.subset_union_right).outside
  have hRi : R (ar 320) = i := (ht0.outside _ (getDigitFrame_off_register (by omega))).trans hi
  have hRj : R (ar 323) = j := (ht0.outside _ (getDigitFrame_off_register (by omega))).trans hj
  have hRb : R (ar 322) = digit (xs[i]?.getD false) :=
    (ht0.outside _ (getDigitFrame_off_register (by omega))).trans hbit
  have hRc : R (ar 324) = carry := (ht0.outside _ (getDigitFrame_off_register (by omega))).trans hcarry
  have hRz : DigitsAt 1 zs f R := by
    intro k hk
    rw [ht0.outside _ (getDigitFrame_off_lane _ _ _ (by decide))]
    exact hd k hk
  have hcode1 := Block.codeAt_right (a := getDigit 326 1 323) hc
  obtain ⟨S, ht1, hSp, hSd, hSc⟩ := product_math_trace w _ _ B f i j
    (digit (xs[i]?.getD false)) (digit (ys[j]?.getD false)) (digit zs[i + j]) carry C
    (Block.codeAt_left hcode1) R hRdata.outPtr hRi hRj hRb hRd hRc (hRz _ (by omega)) hRdata.two hRdata.one
    (by omega) hw4 (digit_le_one _) (digit_le_one _) (digit_le_one _) hc1 (ht0.bound hm) hB
  have ht1' := ht1.weaken (productMathFrame_sub f n)
  have hSo : S oneReg = 1 := (ht1'.weaken (productColumnFrame_sub f n)).outside _
    (arithFrame_off_one _ _) |>.trans hRdata.one
  have hSj : S (ar 323) = j := (ht1.outside _ (by simp [productMathFrame, ar_eq_ar])).trans hRj
  have hSz : DigitsAt 1 zs f S := by
    intro k hk
    rw [ht1.outside _ (by simp [productMathFrame, (ar_ne_lane _ 1 _ (by decide)).symm])]
    exact hRz k hk
  have hc2 := Block.codeAt_right (a := productMath) hcode1
  let T := S.update (laneAddr 1 (f + (i + j))) (total % 2)
  have ht2 : Trace w C B W (p + (getDigit 326 1 323).length + productMath.length) S 2
      (p + (getDigit 326 1 323).length + productMath.length + 2) T := by
    simpa only [hSp, hSd, store_length] using store_trace w _ _ B 327 1 328 C
      (Block.codeAt_left hc2) W S (by decide)
      (by rw [hSp]; exact productColumnFrame_data hij)
      (by rw [hSp]; dsimp [laneAddr]; omega) (ht1.bound (ht0.bound hm)) hSo
  have hTo : T oneReg = 1 := (ht2.weaken (productColumnFrame_sub f n)).outside _
    (arithFrame_off_one _ _) |>.trans hSo
  have hTj : T (ar 323) = j := by simp [T, Finsupp.update_apply, ar_ne_lane, hSj]
  have ht3 := inc_trace w _ q B 323 C (Block.codeAt_right hc2) W T
    (productColumnFrame_register _ _ _ (by decide)) (digitScratch_bound hB (by omega))
    (ht2.bound (ht1.bound (ht0.bound hm))) hTo (by rw [hTj]; omega)
  refine ⟨nd + 15 + 2 + 2, _, by omega, ((ht0'.trans ht1').trans ht2).trans ht3, ?_, ?_, ?_⟩
  · simp [Finsupp.update_apply, hTj]
  · simpa [T, Finsupp.update_apply, ar_ne_lane, ar_eq_ar, total] using hSc
  · have hTd := digits_set_update zs f (i + j) (decide (total % 2 = 1)) S hSz
    rw [digit_mod_two] at hTd
    intro k hk
    simpa only [T, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm, ite_false] using hTd k hk

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
