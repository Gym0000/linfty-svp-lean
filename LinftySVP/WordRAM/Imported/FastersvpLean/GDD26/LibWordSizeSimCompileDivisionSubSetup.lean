import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionScratch
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionSubFrame
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSetList

/-! Maximum length, one extra digit, allocation, and zero carry/index setup. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionArithSetup : Block := maxLength 310 21 1 ⋙ inc 310 ⋙ allocate 22 310 ⋙ set 311 0 ⋙ set 312 0

theorem division_arith_setup_trace (w p q B vp vq f : ℕ) (C : Program)
    (hc : CallCodeAt C p (divisionArithSetup.code p q)) (xs ys : List Bool) (M : Memory)
    (hp : M (ar (ptr 21)) = vp) (hn : M (ar (len 21)) = xs.length) (hd : DigitsAt 1 xs vp M)
    (hqp : M (ar (ptr 1)) = vq) (hqn : M (ar (len 1)) = ys.length) (hqd : DigitsAt 1 ys vq M)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f)
    (hf : M (ar 112) = f) (h2 : M (ar 137) = 2) (ho : M oneReg = 1)
    (hw : f + (max xs.length ys.length + 1) < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    let n := max xs.length ys.length + 1
    ∃ N, Trace w C B (divisionArithFrame f n) p M 19 q N ∧ DivisionArithData xs ys vp vq f n N ∧
      N (ar (len 22)) = n ∧ N (ar 112) = f + n ∧ N (ar 311) = 0 ∧ N (ar 312) = 0 := by
  let n := max xs.length ys.length + 1
  let W := divisionArithFrame f n
  obtain ⟨R, ht0, hRn⟩ := division_maxLength_trace w p _ B 310 21 1 C (Block.codeAt_left hc) M
    (by omega) (by decide) (by decide) hm ho hB
  have hRo := (ht0.outside _ divisionScratch_off_one).trans ho
  have hRf : R (ar 112) = f := (ht0.outside _ (divisionScratch_off_register (by omega))).trans hf
  have hR310 : R (ar 310) + 1 = n := by rw [hRn, hn, hqn]
  have hc1 := Block.codeAt_right (a := maxLength 310 21 1) hc
  have ht1 := inc_trace w _ _ B 310 C (Block.codeAt_left hc1) W R
    (divisionArithFrame_register _ _ _ (by omega)) (divisionScratch_bound hB (by omega)) (ht0.bound hm) hRo
    (by rw [hR310]; dsimp [n] at *; omega)
  let S := R.update (ar 310) n
  have ht1' : Trace w C B W (p + (maxLength 310 21 1).length) R 2
      (p + (maxLength 310 21 1).length + 2) S := by simpa only [hR310, inc_length] using ht1
  have hSo : S oneReg = 1 := by simp [S, Finsupp.update_apply, one_ne_ar, hRo]
  have hSf : S (ar 112) = f := by simp [S, Finsupp.update_apply, ar_eq_ar, hRf]
  have hc2 := Block.codeAt_right (a := inc 310) hc1
  obtain ⟨T, ht2, hTp, hTn, hTf, hT310⟩ := division_allocate_trace w _ _ B f n C
    (Block.codeAt_left hc2) S hSf (by simp [S]) hSo hw (ht1'.bound (ht0.bound hm)) hB
  have hTo := (ht2.outside _ (divisionArithFrame_off_one f n)).trans hSo
  have hc3 := Block.codeAt_right (a := allocate 22 310) hc2
  have ht3 := set_trace w _ _ B 311 0 C (Block.codeAt_left hc3) W T
    (divisionArithFrame_register _ _ _ (by omega)) (divisionScratch_bound hB (by omega))
    (ht2.bound (ht1'.bound (ht0.bound hm))) hTo (by positivity)
  let U := T.update (ar 311) 0
  have hUo : U oneReg = 1 := by simp [U, Finsupp.update_apply, one_ne_ar, hTo]
  have ht4 := set_trace w _ q B 312 0 C (Block.codeAt_right hc3) W U
    (divisionArithFrame_register _ _ _ (by omega)) (divisionScratch_bound hB (by omega))
    (ht3.bound (ht2.bound (ht1'.bound (ht0.bound hm)))) hUo (by positivity)
  let N := U.update (ar 312) 0
  have ht := (((ht0.weaken Finset.subset_union_right).trans ht1').trans ht2).trans (ht3.trans ht4)
  have hreg (j : ℕ) (hj : j ≠ 112 ∧ j ≠ ptr 22 ∧ j ≠ len 22 ∧ j < 300) : N (ar j) = M (ar j) :=
    ht.outside _ (divisionArithFrame_off_register hj)
  refine ⟨N, ht, ⟨⟨(hreg _ (by decide)).trans hp, (hreg _ (by decide)).trans hn, ?_,
    (hreg _ (by decide)).trans hqp, (hreg _ (by decide)).trans hqn, ?_,
    (ht.outside _ (divisionArithFrame_off_one f n)).trans ho, ?_⟩, (hreg _ (by decide)).trans h2, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [ht.outside _ (divisionArithFrame_off_below (by omega))]
    exact hd i hi
  · intro i hi
    rw [ht.outside _ (divisionArithFrame_off_below (by omega))]
    exact hqd i hi
  all_goals simp only [ptr, len, Nat.reduceMul, Nat.reduceAdd] at hTp hTn
  all_goals simp [N, U, n, Finsupp.update_apply, ar_eq_ar, hTp, hTn, hTf, hT310, ptr, len]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
