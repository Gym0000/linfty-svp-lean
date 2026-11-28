import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileShiftBody

/-! Complete physical remainder copy, preserving the old immutable digits. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem shift_copy_trace (w p q B src f : ℕ) (C : Program)
    (hc : CallCodeAt C p (shiftCopy.code p q)) (xs : List Bool)
    (hx : src + xs.length ≤ f) (hw : f + 1 + xs.length < 2 ^ w)
    (hB : ar 344 < B) (ha : 3 * (f + 1 + xs.length) ≤ B) :
    ∀ m i M, i + m = xs.length → M (ar (ptr 20)) = src → M (ar (len 20)) = xs.length →
      M (ar 332) = i → M (ar 331) = f + 1 + i → M oneReg = 1 → DigitsAt 1 xs src M →
      (∀ j < i, M (laneAddr 1 (f + 1 + j)) = digit (xs[j]?.getD false)) → usedCells M ≤ B →
      ∃ nt N, nt ≤ 13 * m + 4 ∧ Trace w C B (shiftCopyFrame f xs.length) p M nt q N ∧
        DigitsAt 1 xs (f + 1) N := by
  intro m
  induction m with
  | zero =>
      intro i M him hp hn hi hd ho hxs hbits hm
      have hin : i = xs.length := by omega
      let R := M.update (ar 333) 0
      have ht : Trace w C B (shiftCopyFrame f xs.length) p M 2 (p + 2) R := by
        simpa only [hi, hn, hin, lt_self_iff_false, ite_false, less_length] using
          less_trace w p _ B 333 332 (len 20) C (Block.loop_test_codeAt hc) _ M
            (shiftCopyFrame_register _ _ _ (by decide)) (digitScratch_bound hB (by omega)) hm ho
      refine ⟨4, R, by omega, Block.loop_stop_trace hc ht (by simp [R])
        (by simp [R, Finsupp.update_apply, one_ne_ar, ho]) (ht.bound hm), ?_⟩
      intro j hj
      simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm,
        List.getElem?_eq_getElem hj] using hbits j (by omega)
  | succ m ih =>
      intro i M him hp hn hi hd ho hxs hbits hm
      have hin : i < xs.length := by omega
      let R := M.update (ar 333) 1
      have ht : Trace w C B (shiftCopyFrame f xs.length) p M 2 (p + 2) R := by
        simpa only [hi, hn, ite_eq_left hin, less_length] using
          less_trace w p _ B 333 332 (len 20) C (Block.loop_test_codeAt hc) _ M
            (shiftCopyFrame_register _ _ _ (by decide)) (digitScratch_bound hB (by omega)) hm ho
      have hRp : R (ar (ptr 20)) = src :=
        (ht.outside _ (shiftCopyFrame_off_register (by decide))).trans hp
      have hRi : R (ar 332) = i := by simp [R, Finsupp.update_apply, ar_eq_ar, hi]
      have hRd : R (ar 331) = f + 1 + i := by simp [R, Finsupp.update_apply, ar_eq_ar, hd]
      have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
      obtain ⟨S, ht1, hSi, hSp, hSb, hSother⟩ := shift_copy_body_trace w _ p B src f xs.length i C
        (Block.loop_body_codeAt hc) R hRp hRi hRd hin (by omega) hw (ht.bound hm) hB ha hRo
      have hSxs : DigitsAt 1 xs src S := by
        intro j hj
        rw [ht1.outside _ (shiftCopyFrame_off_below (by omega))]
        simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hxs j hj
      have hSbits : ∀ j < i + 1, S (laneAddr 1 (f + 1 + j)) = digit (xs[j]?.getD false) := by
        intro j hj
        by_cases he : j = i
        · subst j
          rw [hSb]
          simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm,
            List.getElem?_eq_getElem hin] using hxs i hin
        · rw [hSother j he]
          simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hbits j (by omega)
      have hSn : S (ar (len 20)) = xs.length := by
        rw [ht1.outside _ (shiftCopyFrame_off_register (by decide))]
        simpa [R, Finsupp.update_apply, ar_eq_ar, len] using hn
      obtain ⟨nt, N, hnt, ht2, hNd⟩ := ih (i + 1) S (by omega)
        ((ht1.outside _ (shiftCopyFrame_off_register (by decide))).trans hRp) hSn hSi hSp
        ((ht1.outside _ (shiftCopyFrame_off_one _ _)).trans hRo) hSxs hSbits (ht1.bound (ht.bound hm))
      exact ⟨2 + (10 + 1) + nt, N, by omega,
        (Block.loop_round_trace hc ht (by simp [R]) (ht.bound hm) ht1).trans ht2, hNd⟩

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
