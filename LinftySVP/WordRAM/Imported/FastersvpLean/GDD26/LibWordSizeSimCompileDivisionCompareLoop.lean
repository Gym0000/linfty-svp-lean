import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionCompareBody
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLoop

/-! The bounded comparison loop preserves the comparison of processed prefixes. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_compare_loop_trace (w p q B vp vq n : ℕ) (C : Program)
    (hc : CallCodeAt C p ((loop (less 313 311 310) divisionCompareBody (ar 313)).code p q))
    (xs ys : List Bool) (hxl : xs.length ≤ n) (hyl : ys.length ≤ n)
    (hxi : vp + xs.length < 2 ^ w) (hyi : vq + ys.length < 2 ^ w)
    (hw : n < 2 ^ w) (hw1 : 1 < 2 ^ w) (hB : ar 344 < B) :
    ∀ m i M, i + m = n → DivisionCompareData xs ys vp vq n M → M (ar 311) = i →
      M (ar 314) = (if bitsToNat (xs.take i) < bitsToNat (ys.take i) then 1 else 0) →
      usedCells M ≤ B →
      ∃ nt N, nt ≤ 28 * m + 4 ∧ Trace w C B compareFrame p M nt q N ∧
        N (ar 314) = if bitsToNat xs < bitsToNat ys then 1 else 0 := by
  intro m
  induction m with
  | zero =>
      intro i M him hdata hi hflag hm
      have hin : i = n := by omega
      let R := M.update (ar 313) 0
      have ht : Trace w C B compareFrame p M 2 (p + 2) R := by
        simpa only [hi, hdata.limit, hin, lt_self_iff_false, ite_false, less_length] using
          less_trace w p _ B 313 311 310 C (Block.loop_test_codeAt hc) compareFrame M
            (by simp [compareFrame]) (digitScratch_bound hB (by omega)) hm hdata.one
      refine ⟨4, R, by omega, Block.loop_stop_trace hc ht (by simp [R])
        (by simp [R, Finsupp.update_apply, one_ne_ar, hdata.one]) (ht.bound hm), ?_⟩
      simpa only [R, Finsupp.update_apply, show ar 314 ≠ ar 313 by decide, ite_false, hin,
        List.take_of_length_le hxl, List.take_of_length_le hyl] using hflag
  | succ m ih =>
      intro i M him hdata hi hflag hm
      have hin : i < n := by omega
      let R := M.update (ar 313) 1
      have ht : Trace w C B compareFrame p M 2 (p + 2) R := by
        simpa only [hi, hdata.limit, ite_eq_left hin, less_length] using
          less_trace w p _ B 313 311 310 C (Block.loop_test_codeAt hc) compareFrame M
            (by simp [compareFrame]) (digitScratch_bound hB (by omega)) hm hdata.one
      have hRdata := hdata.frame ht.outside
      have hRi : R (ar 311) = i := by simp [R, Finsupp.update_apply, ar_eq_ar, hi]
      have hRf : R (ar 314) = if bitsToNat (xs.take i) < bitsToNat (ys.take i) then 1 else 0 := by
        simp [R, Finsupp.update_apply, ar_eq_ar, hflag]
      obtain ⟨nb, S, hnb, hb, hSi, hSf⟩ := division_compare_body_trace w _ p B vp vq n i C
        (Block.loop_body_codeAt hc) xs ys R hRdata hRi hRf hxi hyi (by omega) hw1 (ht.bound hm) hB
      have hr := Block.loop_round_trace hc ht (show R (ar 313) ≠ 0 by simp [R]) (ht.bound hm) hb
      obtain ⟨nt, N, hnt, hn, hN⟩ := ih (i + 1) S (by omega) (hRdata.frame hb.outside)
        hSi hSf (hb.bound (ht.bound hm))
      exact ⟨2 + (nb + 1) + nt, N, by omega, hr.trans hn, hN⟩

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
