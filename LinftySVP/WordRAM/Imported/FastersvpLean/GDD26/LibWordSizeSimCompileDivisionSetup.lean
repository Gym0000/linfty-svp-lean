import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionFrame
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductSetup

/-! Allocate every quotient digit and install the initial zero remainder. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionSetup : Block := mov 340 (len 0) ⋙ allocate 2 340 ⋙ zeroFill 2 ⋙ literal 20 0

theorem division_setup_trace (w p q B vx vy f : ℕ) (C : Program)
    (hc : CallCodeAt C p (divisionSetup.code p q)) (xs ys : List Bool) (M : Memory)
    (hp : M (ar (ptr 0)) = vx) (hn : M (ar (len 0)) = xs.length) (hd : DigitsAt 1 xs vx M)
    (hyp : M (ar (ptr 1)) = vy) (hyn : M (ar (len 1)) = ys.length) (hyd : DigitsAt 1 ys vy M)
    (hx : vx + xs.length ≤ f) (hy : vy + ys.length ≤ f)
    (hf : M (ar 112) = f) (h2 : M (ar 137) = 2) (ho : M oneReg = 1)
    (hw : f + xs.length < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + xs.length) ≤ B) :
    ∃ N, Trace w C B (arithFrame f xs.length ∪ literalFrame 20 (f + xs.length) 0) p M (9 * xs.length + 21) q N ∧
      DivisionData xs ys vx vy f N ∧ N (ar 340) = xs.length ∧ N (ar 112) = f + xs.length ∧
      N (ar (ptr 20)) = f + xs.length ∧ N (ar (len 20)) = 0 ∧
      DigitsAt 1 (List.replicate xs.length false) f N := by
  let W := arithFrame f xs.length
  have ht0 := mov_trace w p _ B 340 (len 0) C (Block.codeAt_left hc) W M
    (arithFrame_register _ _ _ (by omega)) (digitScratch_bound hB (by omega)) hm ho
  rw [hn] at ht0
  let R := M.update (ar 340) xs.length
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
  have hc1 := Block.codeAt_right (a := mov 340 (len 0)) hc
  let S := ((R.update (ar (ptr 2)) f).update (ar (len 2)) xs.length).update (ar 112) (f + xs.length)
  have ht1 : Trace w C B W (p + 2) R 6 (p + 2 + 6) S :=
    allocate_trace w _ _ B 2 340 f xs.length C (Block.codeAt_left hc1) W R (by decide) (by decide)
      (by simp [W, arithFrame, literalFrame, literalWrites])
      ⟨digitScratch_bound hB (by decide), digitScratch_bound hB (by decide), digitScratch_bound hB (by decide)⟩
      (by simp [R, Finsupp.update_apply, ar_eq_ar, hf]) (by simp [R]) hRo hw (ht0.bound hm)
  have hSo : S oneReg = 1 := by simp [S, Finsupp.update_apply, one_ne_ar, hRo]
  have hc2 := Block.codeAt_right (a := allocate 2 340) hc1
  obtain ⟨T, ht2, hTd⟩ := zero_fill_trace w _ _ B 2 f xs.length C (Block.codeAt_left hc2) S (by decide)
    (by simp [S, Finsupp.update_apply, ar_eq_ar, ptr, len]) (by simp [S, Finsupp.update_apply, ar_eq_ar, len])
    hSo hw (by omega) (ht1.bound (ht0.bound hm)) (digitScratch_bound hB (by omega)) ha
  have htPre := (ht0.trans ht1).trans (ht2.weaken (zeroFillFrame_sub_arith f xs.length))
  have hTf : T (ar 112) = f + xs.length := by
    rw [ht2.outside _ (zeroFillFrame_off_register (Or.inl (by decide)))]
    simp [S]
  have hTo : T oneReg = 1 := (htPre.outside _ (arithFrame_off_one _ _)).trans ho
  obtain ⟨N, ht3, hNp, hNn, hNf, _⟩ := literal_trace w _ q B 20 (f + xs.length) 0 C
    (Block.codeAt_right (a := zeroFill 2) hc2) T (by decide) hTf hTo (by simpa using hw)
    (htPre.bound hm) (digitScratch_bound hB (by omega)) (by simpa using ha)
  simp only [show (0 : ℕ).bits = [] from rfl, List.length_nil, Nat.mul_zero, Nat.add_zero] at ht3
  have htAll := (htPre.weaken Finset.subset_union_left).trans (ht3.weaken Finset.subset_union_right)
  have hreg (j : ℕ) (hj : j ≠ 112 ∧ j ≠ ptr 2 ∧ j ≠ len 2 ∧ j ≠ ptr 20 ∧ j ≠ len 20 ∧ j < 300) :
      N (ar j) = M (ar j) := htAll.outside _ (Finset.notMem_union.mpr
        ⟨arithFrame_off_register (by omega), literalFrame_off_register _ _ _ _ (by dsimp [ptr, len] at hj ⊢; omega)⟩)
  refine ⟨N, ?_, ⟨(hreg _ (by decide)).trans hp, (hreg _ (by decide)).trans hn, ?_,
    (hreg _ (by decide)).trans hyp, (hreg _ (by decide)).trans hyn, ?_, ?_, ?_,
    (htAll.outside _ (Finset.notMem_union.mpr ⟨arithFrame_off_one _ _, literalFrame_off_one _ _ _⟩)).trans ho,
    (hreg _ (by decide)).trans h2⟩, ?_, by simpa using hNf, hNp, by simpa using hNn, ?_⟩
  · convert htAll using 1 <;> first | rfl | omega
  · intro i hi
    rw [htAll.outside _ (Finset.notMem_union.mpr ⟨arithFrame_off_below (by omega), literalFrame_off_below (by omega)⟩)]
    exact hd i hi
  · intro i hi
    rw [htAll.outside _ (Finset.notMem_union.mpr ⟨arithFrame_off_below (by omega), literalFrame_off_below (by omega)⟩)]
    exact hyd i hi
  · rw [ht3.outside _ (literalFrame_off_register _ _ _ _ (by decide)),
      ht2.outside _ (zeroFillFrame_off_register (Or.inl (by decide)))]
    simp [S, Finsupp.update_apply, ar_eq_ar, ptr, len]
  · rw [ht3.outside _ (literalFrame_off_register _ _ _ _ (by decide)),
      ht2.outside _ (zeroFillFrame_off_register (Or.inl (by decide)))]
    simp [S, Finsupp.update_apply, ar_eq_ar, len]
  · rw [ht3.outside _ (literalFrame_off_register _ _ _ _ (by decide)),
      ht2.outside _ (zeroFillFrame_off_register (Or.inr (by decide)))]
    simp [S, R, Finsupp.update_apply, ar_eq_ar, ptr, len]
  · intro i hi
    rw [ht3.outside _ (literalFrame_off_below (by simp only [List.length_replicate] at hi; omega))]
    exact hTd i hi

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
