import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionSubFrame

/-! One physical carry/borrow round extends the certified output prefix. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_arith_body_trace (w p q B vp vq f n i : ℕ) (s : Bool) (C : Program)
    (hc : CallCodeAt C p ((divisionArithBody s).code p q)) (xs ys : List Bool) (M : Memory)
    (hdata : DivisionArithData xs ys vp vq f n M) (hi : M (ar 311) = i)
    (hcarry : M (ar 312) = (arithDigits s xs ys i).2)
    (hd : DigitsAt 1 (arithDigits s xs ys i).1 f M)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f) (hin : i < n)
    (hw : f + n < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + n) ≤ B) :
    ∃ nb N, nb ≤ 30 ∧ Trace w C B (arithLoopFrame f n) p M nb q N ∧
      N (ar 311) = i + 1 ∧ N (ar 312) = (arithDigits s xs ys (i + 1)).2 ∧
      DigitsAt 1 (arithDigits s xs ys (i + 1)).1 f N := by
  have hstore : (store 309 1 308).length = 2 := rfl
  let W := arithLoopFrame f n
  have hreg (j : ℕ) (hj : j ∈ arithRegs) : ar j ∈ W := arithLoopFrame_register f n j hj
  obtain ⟨na, R, hna, ht0, hd0⟩ := getDigit_trace w p _ B 305 21 311 vp i C
    (Block.codeAt_left hc) xs M (by decide) (by omega) (by omega) hdata.leftPtr hdata.leftLen
    hi hdata.leftDigits hdata.one (by omega) hm hB
  have ht0' := ht0.weaken (getDigitFrame_sub_arith f n 305 (by simp))
  have hRdata := hdata.frame hx hy ht0'.outside
  have hRi : R (ar 311) = i := (ht0.outside _ (getDigitFrame_off_register (by omega))).trans hi
  have hc1 := Block.codeAt_right (a := getDigit 305 21 311) hc
  obtain ⟨nb, S, hnb, ht1, hd1⟩ := getDigit_trace w _ _ B 306 1 311 vq i C
    (Block.codeAt_left hc1) ys R (by decide) (by omega) (by omega) hRdata.rightPtr hRdata.rightLen
    hRi hRdata.rightDigits hRdata.one (by omega) (ht0.bound hm) hB
  have ht1' := ht1.weaken (getDigitFrame_sub_arith f n 306 (by simp))
  have hSdata := hRdata.frame hx hy ht1'.outside
  have hSi : S (ar 311) = i := (ht1.outside _ (getDigitFrame_off_register (by omega))).trans hRi
  have hSd0 : S (ar 305) = digit (xs[i]?.getD false) :=
    (ht1.outside _ (getDigitFrame_off_register (by omega))).trans hd0
  have hSc : S (ar 312) = (arithDigits s xs ys i).2 :=
    (ht1.outside _ (getDigitFrame_off_register (by omega))).trans
      ((ht0.outside _ (getDigitFrame_off_register (by omega))).trans hcarry)
  have hc2 := Block.codeAt_right (a := getDigit 306 1 311) hc1
  let t := if s then digit (xs[i]?.getD false) + 2 - digit (ys[i]?.getD false) -
    (arithDigits s xs ys i).2 else digit (xs[i]?.getD false) + digit (ys[i]?.getD false) +
    (arithDigits s xs ys i).2
  obtain ⟨T, ht2, hTd, hTc⟩ := digit_step_trace w _ _ B s
    (digit (xs[i]?.getD false)) (digit (ys[i]?.getD false)) (arithDigits s xs ys i).2 C
    (Block.codeAt_left hc2) S hSd0 hd1 hSc hSdata.two hSdata.one hw4
    (digit_le_one _) (digit_le_one _) (arithDigits_carry s xs ys i) (ht1.bound (ht0.bound hm)) hB
  have ht2' := ht2.weaken (digitStepFrame_sub_arith f n)
  have hTdata := hSdata.frame hx hy ht2'.outside
  have hTi : T (ar 311) = i :=
    (ht2.outside _ (by simp [digitStepFrame, ar_eq_ar])).trans hSi
  have hTprefix : DigitsAt 1 (arithDigits s xs ys i).1 f T := by
    intro j hj
    rw [ht2.outside _ (by simp [digitStepFrame, (ar_ne_lane _ 1 _ (by decide)).symm]),
      ht1.outside _ (getDigitFrame_off_lane _ _ _ (by decide)),
      ht0.outside _ (getDigitFrame_off_lane _ _ _ (by decide))]
    exact hd j hj
  have hc3 := Block.codeAt_right (a := digitStep s) hc2
  let r := p + (getDigit 305 21 311).length + (getDigit 306 1 311).length + (digitStep s).length
  let U := T.update (ar 309) (f + i)
  have ht3 : Trace w C B W r T 2 (r + 2) U := by
    simpa only [hTdata.outPtr, hTi, add_length] using add_trace w _ _ B 309 (ptr 22) 311 C
      (Block.codeAt_left hc3) W T (hreg _ (by decide)) (digitScratch_bound hB (by omega))
      (ht2.bound (ht1.bound (ht0.bound hm))) hTdata.one (by rw [hTdata.outPtr, hTi]; omega)
  have hUo : U oneReg = 1 := by simp [U, Finsupp.update_apply, one_ne_ar, hTdata.one]
  have hUd : U (ar 308) = t % 2 := by
    simpa only [U, Finsupp.update_apply, ar_eq_ar, Nat.reduceEqDiff, ↓reduceIte] using hTd
  have hc4 := Block.codeAt_right (a := add 309 (ptr 22) 311) hc3
  let V := U.update (laneAddr 1 (f + i)) (t % 2)
  have ht4 : Trace w C B W (r + 2) U 2 (r + 2 + 2) V := by
    simpa only [show U (ar 309) = f + i by simp [U], hUd, hstore, add_length, r] using store_trace w _ _ B 309 1 308 C
      (Block.codeAt_left hc4) W U (by decide)
      (by simp only [show U (ar 309) = f + i by simp [U]]; exact arithLoopFrame_data hin)
      (by simp only [show U (ar 309) = f + i by simp [U]]; dsimp [laneAddr]; omega) (ht3.bound (ht2.bound (ht1.bound (ht0.bound hm)))) hUo
  have hVo : V oneReg = 1 := by
    have hne : oneReg ≠ laneAddr 1 (f + i) := by dsimp [oneReg, laneAddr]; omega
    simp [V, Finsupp.update_apply, hne, hUo]
  have hVi : V (ar 311) = i := by simp [V, U, Finsupp.update_apply, ar_ne_lane, ar_eq_ar, hTi]
  let N := V.update (ar 311) (i + 1)
  have ht5 : Trace w C B W (r + 2 + 2) V 2 q N := by
    simpa only [hVi, hstore, add_length, r] using inc_trace w _ q B 311 C (Block.codeAt_right hc4) W V
      (hreg _ (by decide)) (digitScratch_bound hB (by omega))
      (ht4.bound (ht3.bound (ht2.bound (ht1.bound (ht0.bound hm))))) hVo (by rw [hVi]; omega)
  refine ⟨na + nb + (if s then 10 else 7) + 2 + 2 + 2, N, by split <;> omega,
    ((((ht0'.trans ht1').trans ht2').trans ht3).trans ht4).trans ht5, ?_, ?_, ?_⟩
  · simp [N]
  · simpa only [N, V, U, Finsupp.update_apply, ar_ne_lane _ 1 _ (by decide), ar_eq_ar, Nat.reduceEqDiff,
      ↓reduceIte, arithDigits] using hTc
  · intro j hj
    change j < ((arithDigits s xs ys i).1 ++ [decide (t % 2 = 1)]).length at hj
    change N (laneAddr 1 (f + j)) = digit (((arithDigits s xs ys i).1 ++ [decide (t % 2 = 1)])[j])
    have hlen := arithDigits_length s xs ys i
    by_cases hj' : j < i
    · have hne : laneAddr 1 (f + j) ≠ laneAddr 1 (f + i) := by dsimp [laneAddr]; omega
      simp only [N, V, U, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm,
        hne, ↓reduceIte, List.getElem_append_left (by omega : j < (arithDigits s xs ys i).1.length)]
      exact hTprefix j (by omega)
    · have he : j = i := by simp only [List.length_append, List.length_singleton, hlen] at hj; omega
      subst j
      simp [N, V, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm,
        List.getElem_append_right (by omega : i ≥ (arithDigits s xs ys i).1.length), hlen, digit_mod_two]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
