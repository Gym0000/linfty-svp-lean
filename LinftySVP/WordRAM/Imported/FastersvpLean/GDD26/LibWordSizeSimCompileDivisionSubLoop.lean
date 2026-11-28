import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionSubBody

/-! Full physical addition/subtraction loop by induction on remaining digits. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_arith_loop_trace (w p q B vp vq f n : ℕ) (s : Bool) (C : Program)
    (hc : CallCodeAt C p ((loop (less 313 311 310) (divisionArithBody s) (ar 313)).code p q))
    (xs ys : List Bool) (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f)
    (hw : f + n < 2 ^ w) (hw4 : 4 ≤ 2 ^ w) (hB : ar 344 < B) (ha : 3 * (f + n) ≤ B) :
    ∀ m i M, i + m = n → DivisionArithData xs ys vp vq f n M → M (ar 311) = i →
      M (ar 312) = (arithDigits s xs ys i).2 → DigitsAt 1 (arithDigits s xs ys i).1 f M →
      usedCells M ≤ B →
      ∃ nt N, nt ≤ 33 * m + 4 ∧ Trace w C B (arithLoopFrame f n) p M nt q N ∧
        N (ar 312) = (arithDigits s xs ys n).2 ∧ DigitsAt 1 (arithDigits s xs ys n).1 f N := by
  intro m
  induction m with
  | zero =>
      intro i M him hdata hi hcarry hd hm
      have hin : i = n := by omega
      let R := M.update (ar 313) 0
      have ht : Trace w C B (arithLoopFrame f n) p M 2 (p + 2) R := by
        simpa only [hi, hdata.limit, hin, lt_self_iff_false, ite_false, less_length] using
          less_trace w p _ B 313 311 310 C (Block.loop_test_codeAt hc) (arithLoopFrame f n) M
            (arithLoopFrame_register _ _ _ (by decide)) (digitScratch_bound hB (by omega)) hm hdata.one
      refine ⟨4, R, by omega, Block.loop_stop_trace hc ht (by simp [R])
        (by simp [R, Finsupp.update_apply, one_ne_ar, hdata.one]) (ht.bound hm), ?_, ?_⟩
      · simpa only [R, Finsupp.update_apply, ar_eq_ar, Nat.reduceEqDiff, ↓reduceIte, hin] using hcarry
      · intro j hj
        simp only [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm, ↓reduceIte]
        exact hin ▸ hd j (hin.symm ▸ hj)
  | succ m ih =>
      intro i M him hdata hi hcarry hd hm
      let R := M.update (ar 313) 1
      have ht : Trace w C B (arithLoopFrame f n) p M 2 (p + 2) R := by
        simpa only [hi, hdata.limit, ite_eq_left (show i < n by omega), less_length] using
          less_trace w p _ B 313 311 310 C (Block.loop_test_codeAt hc) (arithLoopFrame f n) M
            (arithLoopFrame_register _ _ _ (by decide)) (digitScratch_bound hB (by omega)) hm hdata.one
      have hRdata := hdata.frame hx hy ht.outside
      have hRi : R (ar 311) = i := by simp [R, Finsupp.update_apply, ar_eq_ar, hi]
      have hRc : R (ar 312) = (arithDigits s xs ys i).2 := by simp [R, Finsupp.update_apply, ar_eq_ar, hcarry]
      have hRd : DigitsAt 1 (arithDigits s xs ys i).1 f R := by
        intro j hj
        simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hd j hj
      obtain ⟨nb, S, hnb, hb, hSi, hSc, hSd⟩ := division_arith_body_trace w _ p B vp vq f n i s C
        (Block.loop_body_codeAt hc) xs ys R hRdata hRi hRc hRd hx hy (by omega) hw hw4 (ht.bound hm) hB ha
      have hr := Block.loop_round_trace hc ht (show R (ar 313) ≠ 0 by simp [R]) (ht.bound hm) hb
      obtain ⟨nt, N, hnt, hn, hNc, hNd⟩ := ih (i + 1) S (by omega) (hRdata.frame hx hy hb.outside)
        hSi hSc hSd (hb.bound (ht.bound hm))
      exact ⟨2 + (nb + 1) + nt, N, by omega, hr.trans hn, hNc, hNd⟩

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
