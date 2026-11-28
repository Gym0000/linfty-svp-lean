import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductRow

/-! Every physical row of the product, with a single quadratic execution bound. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem product_rows_trace (w p q B vp vq f n : ℕ) (C : Program)
    (hc : CallCodeAt C p (productRows.code p q)) (xs ys : List Bool)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f) (hn : xs.length + ys.length < n)
    (hw : f + n < 2 ^ w) (hw4 : 4 ≤ 2 ^ w) (hB : ar 344 < B) (ha : 3 * (f + n) ≤ B) :
    ∀ m i M zs, i + m = xs.length → ProductData xs ys vp vq f M → zs.length = n →
      M (ar 320) = i → DigitsAt 1 zs f M →
      bitsToNat zs = bitsToNat (xs.take i) * bitsToNat ys →
      (∀ k (hk : k < zs.length), i + ys.length ≤ k → zs[k] = false) → usedCells M ≤ B →
      ∃ nt N us, nt ≤ (29 * ys.length + 26) * m + 4 ∧ Trace w C B (productRowFrame f n) p M nt q N ∧
        us.length = n ∧ DigitsAt 1 us f N ∧ bitsToNat us = bitsToNat xs * bitsToNat ys := by
  intro m
  induction m with
  | zero =>
      intro i M zs him hdata hz hi hd hbal htail hm
      have hin : i = xs.length := by omega
      let R := M.update (ar 321) 0
      have ht : Trace w C B (productRowFrame f n) p M 2 (p + 2) R := by
        simpa only [hi, hdata.leftLen, hin, lt_self_iff_false, ite_false, less_length, productRowFrame, R] using
          less_trace w p _ B 321 320 (len 0) C (Block.loop_test_codeAt hc) _ M
            (Finset.mem_union_left _ (by simp)) (digitScratch_bound hB (by omega)) hm hdata.one
      refine ⟨4, R, zs, by omega, Block.loop_stop_trace hc ht (by simp [R])
        (by simp [R, Finsupp.update_apply, one_ne_ar, hdata.one]) (ht.bound hm), hz, ?_, ?_⟩
      · intro k hk
        simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hd k hk
      · simpa only [hin, List.take_length] using hbal
  | succ m ih =>
      intro i M zs him hdata hz hi hd hbal htail hm
      have hin : i < xs.length := by omega
      let R := M.update (ar 321) 1
      have ht : Trace w C B (productRowFrame f n) p M 2 (p + 2) R := by
        simpa only [hi, hdata.leftLen, ite_eq_left hin, less_length, productRowFrame, R] using
          less_trace w p _ B 321 320 (len 0) C (Block.loop_test_codeAt hc) _ M
            (Finset.mem_union_left _ (by simp)) (digitScratch_bound hB (by omega)) hm hdata.one
      have hRdata := hdata.frame hx hy ht.outside
      have hRi : R (ar 320) = i := by simp [R, Finsupp.update_apply, ar_eq_ar, hi]
      have hRd : DigitsAt 1 zs f R := by
        intro k hk
        simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hd k hk
      obtain ⟨nb, S, us, hnb, ht1, hSi, hus, hSd, hbalS, htailS⟩ := product_row_trace w _ p B vp vq f n i C
        (Block.loop_body_codeAt hc) xs ys zs R hRdata hz hRi hRd hbal htail hx hy (by omega) hw hw4
        (ht.bound hm) hB ha
      obtain ⟨nt, N, vs, hnt, ht2, hvs, hNd, hval⟩ := ih (i + 1) S us (by omega)
        (hRdata.frame hx hy ht1.outside) hus hSi hSd hbalS htailS (ht1.bound (ht.bound hm))
      refine ⟨2 + (nb + 1) + nt, N, vs, ?_,
        (Block.loop_round_trace hc ht (by simp [R]) (ht.bound hm) ht1).trans ht2, hvs, hNd, hval⟩
      rw [Nat.mul_succ]
      omega

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
