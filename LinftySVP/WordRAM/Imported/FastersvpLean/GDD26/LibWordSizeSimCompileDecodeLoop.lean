import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDecodeDigits
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLoop
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize

/-! Every high-to-low decoding round and the final zero test. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem decode_loop_trace (w p q B slot r vp : ℕ) (C : Program)
    (hc : CallCodeAt C p ((loop (mov 313 310) (decodeBody slot r) (ar 313)).code p q))
    (xs : List Bool) (hslot : slot < 50) (hr : 344 < r)
    (hw : vp + xs.length < 2 ^ w) (hval : bitsToNat xs < 2 ^ w)
    (hB : ar 344 < B) (hrB : ar r < B) :
    ∀ n M, n ≤ xs.length → M (ar (ptr slot)) = vp → DigitsAt 1 xs vp M →
      M oneReg = 1 → M (ar 310) = n → M (ar r) = bitsToNat (xs.drop n) → usedCells M ≤ B →
      ∃ N, Trace w C B (decodeFrame r) p M (13 * n + 4) q N ∧ N (ar r) = bitsToNat xs := by
  intro n
  induction n with
  | zero =>
      intro M hn hp hd ho hi hv hm
      let R := M.update (ar 313) 0
      have ht : Trace w C B (decodeFrame r) p M 2 (p + 2) R := by
        simpa only [hi, mov_length, R] using mov_trace w p _ B 313 310 C (Block.loop_test_codeAt hc) (decodeFrame r) M
          (by simp [decodeFrame]) (digitScratch_bound hB (by omega)) hm ho
      refine ⟨R, Block.loop_stop_trace hc ht (by simp [R])
        (by simp [R, Finsupp.update_apply, one_ne_ar, ho]) (ht.bound hm), ?_⟩
      simpa [R, Finsupp.update_apply, ar_eq_ar, show r ≠ 313 by omega] using hv
  | succ n ih =>
      intro M hn hp hd ho hi hv hm
      let R := M.update (ar 313) (n + 1)
      have ht : Trace w C B (decodeFrame r) p M 2 (p + 2) R := by
        simpa only [hi, mov_length, R] using mov_trace w p _ B 313 310 C (Block.loop_test_codeAt hc) (decodeFrame r) M
          (by simp [decodeFrame]) (digitScratch_bound hB (by omega)) hm ho
      have hRp : R (ar (ptr slot)) = vp := by
        have : ptr slot ≠ 313 := by dsimp [ptr]; omega
        simpa [R, Finsupp.update_apply, ar_eq_ar, this] using hp
      have hRd : DigitsAt 1 xs vp R := by
        intro i hi
        simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hd i hi
      have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
      obtain ⟨S, hb, hSn, hSv⟩ := decode_body_trace w _ p B slot r vp n C (Block.loop_body_codeAt hc)
        xs R hslot hr (by omega) hRp (by simp [R, Finsupp.update_apply, ar_eq_ar, hi])
        (by simpa [R, Finsupp.update_apply, ar_eq_ar, show r ≠ 313 by omega] using hv)
        hRd hRo hw hval (ht.bound hm) hB hrB
      have hSp : S (ar (ptr slot)) = vp := (hb.outside _ (decodeFrame_off_register (by
        have : ptr slot < 300 := by dsimp [ptr]; omega
        omega))).trans hRp
      have hSd : DigitsAt 1 xs vp S := by
        intro i hi; rw [hb.outside _ (decodeFrame_off_lane _ _ _ (by decide))]; exact hRd i hi
      have hSo := (hb.outside _ (decodeFrame_off_one r)).trans hRo
      obtain ⟨N, htail, hNv⟩ := ih S (by omega) hSp hSd hSo hSn hSv (hb.bound (ht.bound hm))
      have hround := Block.loop_round_trace hc ht (show R (ar 313) ≠ 0 by simp [R]) (ht.bound hm) hb
      refine ⟨N, ?_, hNv⟩
      convert hround.trans htail using 1 <;> omega

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
