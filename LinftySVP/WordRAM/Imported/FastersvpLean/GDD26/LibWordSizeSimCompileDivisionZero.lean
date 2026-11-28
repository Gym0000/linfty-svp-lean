import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileZeroFill
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionDigits

/-! Complete zero-divisor traces for both quotient and remainder. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_zero_trace (remainder : Bool) (w p q B f vp : ℕ) (C : Program)
    (hc : CallCodeAt C p ((quotientRemainder remainder 0 1 2).code p q)) (xs : List Bool) (M : Memory)
    (hp : M (ar (ptr 0)) = vp) (hn : M (ar (len 0)) = xs.length) (hd : DigitsAt 1 xs vp M)
    (hzero : M (ar (len 1)) = 0) (hf : M (ar 112) = f) (ho : M oneReg = 1)
    (hxs : vp + xs.length ≤ f) (hw : f < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 344 < B)
    (ha : 3 * f ≤ B) :
    ∃ nt N v, nt ≤ 7 ∧ Trace w C B (arithFrame f 0) p M nt q N ∧
      N (ar (ptr 2)) = v ∧ N (ar (len 2)) = (if remainder then xs else []).length ∧
      N (ar 112) = f ∧ DigitsAt 1 (if remainder then xs else []) v N ∧
      v + (if remainder then xs else []).length ≤ f := by
  cases remainder with
  | false =>
      obtain ⟨N, ht, hNp, hNn, hNf, hNd⟩ := literal_trace w _ q B 2 f 0 C
        (Block.branch_no_codeAt hc) M (by decide) hf ho (by simpa using hw) hm (digitScratch_bound hB (by omega)) (by simpa using ha)
      have ht' := ht.weaken (show literalFrame 2 f 0 ⊆ arithFrame f 0 from Finset.subset_union_left)
      refine ⟨7, N, f, by omega, Block.branch_no_trace hc hzero ho hm ht', ?_, ?_, ?_, ?_, by simp⟩
      · exact hNp
      · simpa using hNn
      · simpa using hNf
      · simpa using hNd
  | true =>
      let W := arithFrame f 0
      have ht := assign_trace w _ q B 2 0 C (Block.branch_no_codeAt hc) W M
        (arithFrame_register _ _ _ (by simp)) (arithFrame_register _ _ _ (by simp))
        (digitScratch_bound hB (by decide)) (digitScratch_bound hB (by decide)) hm ho
      let N := (M.update (ar (ptr 2)) vp).update (ar (len 2)) xs.length
      simp only [hp, hn] at ht
      refine ⟨6, N, vp, by omega, Block.branch_no_trace hc hzero ho hm ht, ?_, ?_, ?_, ?_, hxs⟩
      · simp [N, Finsupp.update_apply, ar_eq_ar, ptr, len]
      · simp [N]
      · simp [N, Finsupp.update_apply, ar_eq_ar, ptr, len, hf]
      · intro i hi
        simpa [N, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hd i hi

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
