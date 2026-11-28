import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileCompareBody

/-! The comparison kernel instantiated at the division trial and divisor slots. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionCompareBody : Block := getDigit 305 21 311 ⋙ getDigit 306 1 311 ⋙ compareUpdate ⋙ inc 311

structure DivisionCompareData (xs ys : List Bool) (vp vq n : ℕ) (M : Memory) : Prop where
  leftPtr : M (ar (ptr 21)) = vp
  leftLen : M (ar (len 21)) = xs.length
  leftDigits : DigitsAt 1 xs vp M
  rightPtr : M (ar (ptr 1)) = vq
  rightLen : M (ar (len 1)) = ys.length
  rightDigits : DigitsAt 1 ys vq M
  one : M oneReg = 1
  limit : M (ar 310) = n

theorem DivisionCompareData.frame {xs ys vp vq n M N} (h : DivisionCompareData xs ys vp vq n M)
    (hf : Outside compareFrame M N) : DivisionCompareData xs ys vp vq n N := by
  refine ⟨(hf _ (compareFrame_off_register (by decide))).trans h.leftPtr,
    (hf _ (compareFrame_off_register (by decide))).trans h.leftLen, ?_,
    (hf _ (compareFrame_off_register (by decide))).trans h.rightPtr,
    (hf _ (compareFrame_off_register (by decide))).trans h.rightLen, ?_,
    (hf _ compareFrame_off_one).trans h.one,
    (hf _ (compareFrame_off_register (by decide))).trans h.limit⟩
  · intro i hi; rw [hf _ (compareFrame_off_lane 1 _ (by decide))]; exact h.leftDigits i hi
  · intro i hi; rw [hf _ (compareFrame_off_lane 1 _ (by decide))]; exact h.rightDigits i hi

theorem division_compare_body_trace (w p q B vp vq n i : ℕ) (C : Program)
    (hc : CallCodeAt C p (divisionCompareBody.code p q)) (xs ys : List Bool) (M : Memory)
    (hdata : DivisionCompareData xs ys vp vq n M) (hi : M (ar 311) = i)
    (hflag : M (ar 314) = if bitsToNat (xs.take i) < bitsToNat (ys.take i) then 1 else 0)
    (hxi : vp + xs.length < 2 ^ w) (hyi : vq + ys.length < 2 ^ w)
    (hinc : i + 1 < 2 ^ w) (hw : 1 < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    ∃ nb N, nb ≤ 25 ∧ Trace w C B compareFrame p M nb q N ∧
      N (ar 311) = i + 1 ∧
      N (ar 314) = if bitsToNat (xs.take (i + 1)) < bitsToNat (ys.take (i + 1)) then 1 else 0 := by
  obtain ⟨na, R, hna, ht0, hd0⟩ := getDigit_trace w p _ B 305 21 311 vp i C
    (Block.codeAt_left hc) xs M (by decide) (by omega) (by omega) hdata.leftPtr hdata.leftLen
    hi hdata.leftDigits hdata.one hxi hm hB
  have ht0' := ht0.weaken (getDigitFrame_sub_compare 305 (by simp))
  have hRdata := hdata.frame ht0'.outside
  have hRi : R (ar 311) = i := (ht0.outside _ (getDigitFrame_off_register (by omega))).trans hi
  have hc1 := Block.codeAt_right (a := getDigit 305 21 311) hc
  obtain ⟨nb, S, hnb, ht1, hd1⟩ := getDigit_trace w _ _ B 306 1 311 vq i C
    (Block.codeAt_left hc1) ys R (by decide) (by omega) (by omega) hRdata.rightPtr hRdata.rightLen
    hRi hRdata.rightDigits hRdata.one hyi (ht0.bound hm) hB
  have ht1' := ht1.weaken (getDigitFrame_sub_compare 306 (by simp))
  have hSdata := hRdata.frame ht1'.outside
  have hSi : S (ar 311) = i := (ht1.outside _ (getDigitFrame_off_register (by omega))).trans hRi
  have hSd0 : S (ar 305) = digit (xs[i]?.getD false) :=
    (ht1.outside _ (getDigitFrame_off_register (by omega))).trans hd0
  have hSf : S (ar 314) = M (ar 314) :=
    (ht1.outside _ (getDigitFrame_off_register (by omega))).trans
      (ht0.outside _ (getDigitFrame_off_register (by omega)))
  have hc2 := Block.codeAt_right (a := getDigit 306 1 311) hc1
  obtain ⟨nu, T, hnu, ht2, hTf⟩ := compare_update_trace w _ _ B C
    (Block.codeAt_left hc2) S (ht1.bound (ht0.bound hm)) hSdata.one hB hw
  have hsub : compareUpdateFrame ⊆ compareFrame := by
    intro a ha
    simp only [compareUpdateFrame, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [compareFrame]
  have ht2' := ht2.weaken hsub
  have hTdata := hSdata.frame ht2'.outside
  have hTi : T (ar 311) = i := (ht2.outside _ (by simp [compareUpdateFrame, ar_eq_ar])).trans hSi
  have ht3 := inc_trace w _ q B 311 C (Block.codeAt_right hc2) compareFrame T
    (by simp [compareFrame]) (digitScratch_bound hB (by omega))
    (ht2.bound (ht1.bound (ht0.bound hm))) hTdata.one (by rw [hTi]; exact hinc)
  refine ⟨na + nb + nu + 2, _, by omega, ((ht0'.trans ht1').trans ht2').trans ht3, ?_, ?_⟩
  · simp [hTi]
  · simp only [Finsupp.update_apply, show ar 314 ≠ ar 311 by decide, ↓reduceIte]
    rw [hTf, hSd0, hd1, hSf, hflag, ← comparison_prefix_step]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
