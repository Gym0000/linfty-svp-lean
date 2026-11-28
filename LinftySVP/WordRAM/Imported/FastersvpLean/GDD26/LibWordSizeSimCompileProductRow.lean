import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductRowFinish

/-! One complete schoolbook row, reusing the general column loop. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem product_row_trace (w p q B vp vq f n i : ℕ) (C : Program)
    (hc : CallCodeAt C p (productRow.code p q)) (xs ys zs : List Bool) (M : Memory)
    (hdata : ProductData xs ys vp vq f M) (hz : zs.length = n) (hi : M (ar 320) = i)
    (hd : DigitsAt 1 zs f M) (hbal : bitsToNat zs = bitsToNat (xs.take i) * bitsToNat ys)
    (htail : ∀ k (hk : k < zs.length), i + ys.length ≤ k → zs[k] = false)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f) (hin : i + ys.length < n)
    (hw : f + n < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + n) ≤ B) :
    ∃ nt N us, nt ≤ 29 * ys.length + 23 ∧ Trace w C B (productRowFrame f n) p M nt q N ∧
      N (ar 320) = i + 1 ∧ us.length = n ∧ DigitsAt 1 us f N ∧
      bitsToNat us = bitsToNat (xs.take (i + 1)) * bitsToNat ys ∧
      (∀ k (hk : k < us.length), i + 1 + ys.length ≤ k → us[k] = false) := by
  let W := productRowFrame f n
  obtain ⟨nd, R, hnd, ht0, hRb⟩ := getDigit_wide_trace w p _ B 322 0 320 vp i C
    (Block.codeAt_left hc) xs M (by decide) (by omega) (by omega) hdata.leftPtr hdata.leftLen
    hi hdata.leftDigits hdata.one (by omega) hm hB
  have ht0' := ht0.weaken (show getDigitFrame 322 ⊆ W from by
    intro a ha
    simp only [getDigitFrame, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Finset.mem_union_right _ (productColumnFrame_register _ _ _ (by decide))
    · exact Finset.mem_union_right _ (productColumnFrame_register _ _ _ (by decide))
    · exact Finset.mem_union_left _ (by simp))
  have hRdata := hdata.frame hx hy ht0'.outside
  have hRi : R (ar 320) = i := (ht0.outside _ (getDigitFrame_off_register (by omega))).trans hi
  have hcode1 := Block.codeAt_right (a := getDigit 322 0 320) hc
  have ht1 := set_trace w _ _ B 323 0 C (Block.codeAt_left hcode1) W R
    (Finset.mem_union_right _ (productColumnFrame_register _ _ _ (by decide)))
    (digitScratch_bound hB (by omega)) (ht0.bound hm) hRdata.one (by positivity)
  have hcode2 := Block.codeAt_right (a := set 323 0) hcode1
  have ht2 := set_trace w _ _ B 324 0 C (Block.codeAt_left hcode2) W _
    (Finset.mem_union_right _ (productColumnFrame_register _ _ _ (by decide)))
    (digitScratch_bound hB (by omega)) (ht1.bound (ht0.bound hm))
    (by simp [Finsupp.update_apply, one_ne_ar, hRdata.one]) (by positivity)
  let S := (R.update (ar 323) 0).update (ar 324) 0
  have htPre := (ht0'.trans ht1).trans ht2
  have hSdata : ProductData xs ys vp vq f S := hdata.frame hx hy htPre.outside
  have hSi : S (ar 320) = i := by simp [S, Finsupp.update_apply, ar_eq_ar, hRi]
  have hSb : S (ar 322) = digit (xs[i]?.getD false) := by simp [S, Finsupp.update_apply, ar_eq_ar, hRb]
  have hSd : DigitsAt 1 zs f S := by
    intro k hk
    simp only [S, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm, ite_false]
    rw [ht0.outside _ (getDigitFrame_off_lane _ _ _ (by decide))]
    exact hd k hk
  have hcode3 := Block.codeAt_right (a := set 324 0) hcode2
  obtain ⟨nl, T, us, carry, hnl, ht3, hus, hc1, hTc, hTd, hbalT, htailT⟩ :=
    product_columns_trace w _ _ B vp vq f n i C (Block.codeAt_left hcode3) xs ys hx hy hin hw hw4 hB ha
      ys.length 0 S zs 0 (by omega) hSdata hz hSi (by simp [S, Finsupp.update_apply, ar_eq_ar]) hSb
      (by simp [S]) (by omega) hSd (by simpa [bitsToNat] using hbal) htail (htPre.bound hm)
  have ht3' := ht3.weaken (show productColumnFrame f n ⊆ W from Finset.subset_union_right)
  have hTdata := hSdata.frame hx hy ht3'.outside
  have hTi : T (ar 320) = i := (ht3.outside _ (productColumnFrame_off_register (by decide))).trans hSi
  obtain ⟨N, ht4, hNi, hNd⟩ := product_row_finish_trace w _ q B vp vq f n i carry C
    (Block.codeAt_right (a := productColumns) hcode3) xs ys us T hTdata hus hTi hTc hc1 hTd hin hw
    (ht3.bound (htPre.bound hm)) hB ha
  let vs := us.set (i + ys.length) (decide (carry = 1))
  refine ⟨nd + 2 + 2 + nl + 8, N, vs, by omega, (htPre.trans ht3').trans ht4, hNi,
    by simp [vs, hus], hNd, ?_, ?_⟩
  · exact schoolbook_row_finish xs ys us i carry (by omega) hc1 (htailT _ (by omega) le_rfl) hbalT
  · intro k hk hhigh
    have hki : i + ys.length ≠ k := by omega
    simpa [vs, List.getElem_set_ne hki] using htailT k (by simpa [vs] using hk) (by omega)

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
