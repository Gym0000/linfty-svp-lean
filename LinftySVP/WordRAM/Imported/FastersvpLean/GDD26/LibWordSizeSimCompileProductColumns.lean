import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductColumn

/-! The physical column loop and its schoolbook value invariant, proved once. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem product_columns_trace (w p q B vp vq f n i : ℕ) (C : Program)
    (hc : CallCodeAt C p (productColumns.code p q)) (xs ys : List Bool)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f) (hin : i + ys.length < n)
    (hw : f + n < 2 ^ w) (hw4 : 4 ≤ 2 ^ w) (hB : ar 344 < B) (ha : 3 * (f + n) ≤ B) :
    ∀ m j M zs carry, j + m = ys.length → ProductData xs ys vp vq f M → zs.length = n →
      M (ar 320) = i → M (ar 323) = j → M (ar 322) = digit (xs[i]?.getD false) →
      M (ar 324) = carry → carry ≤ 1 → DigitsAt 1 zs f M →
      bitsToNat zs + 2 ^ (i + j) * carry = bitsToNat (xs.take i) * bitsToNat ys +
        digit (xs[i]?.getD false) * 2 ^ i * bitsToNat (ys.take j) →
      (∀ k (hk : k < zs.length), i + ys.length ≤ k → zs[k] = false) → usedCells M ≤ B →
      ∃ nt N us c, nt ≤ 29 * m + 4 ∧ Trace w C B (productColumnFrame f n) p M nt q N ∧
        us.length = n ∧ c ≤ 1 ∧ N (ar 324) = c ∧ DigitsAt 1 us f N ∧
        bitsToNat us + 2 ^ (i + ys.length) * c = bitsToNat (xs.take i) * bitsToNat ys +
          digit (xs[i]?.getD false) * 2 ^ i * bitsToNat ys ∧
        (∀ k (hk : k < us.length), i + ys.length ≤ k → us[k] = false) := by
  intro m
  induction m with
  | zero =>
      intro j M zs carry hjm hdata hz hi hj hb hcarry hc1 hd hbal htail hm
      have hjn : j = ys.length := by omega
      let R := M.update (ar 325) 0
      have ht : Trace w C B (productColumnFrame f n) p M 2 (p + 2) R := by
        simpa only [hj, hdata.rightLen, hjn, lt_self_iff_false, ite_false, less_length] using
          less_trace w p _ B 325 323 (len 1) C (Block.loop_test_codeAt hc) _ M
            (productColumnFrame_register _ _ _ (by decide)) (digitScratch_bound hB (by omega)) hm hdata.one
      refine ⟨4, R, zs, carry, by omega, Block.loop_stop_trace hc ht (by simp [R])
        (by simp [R, Finsupp.update_apply, one_ne_ar, hdata.one]) (ht.bound hm), hz, hc1,
        ?_, ?_, ?_, htail⟩
      · simpa [R, Finsupp.update_apply, ar_eq_ar] using hcarry
      · intro k hk
        simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hd k hk
      · simpa only [hjn, List.take_length] using hbal
  | succ m ih =>
      intro j M zs carry hjm hdata hz hi hj hb hcarry hc1 hd hbal htail hm
      have hjn : j < ys.length := by omega
      let W := productColumnFrame f n
      let R := M.update (ar 325) 1
      have ht : Trace w C B W p M 2 (p + 2) R := by
        simpa only [hj, hdata.rightLen, ite_eq_left hjn, less_length] using
          less_trace w p _ B 325 323 (len 1) C (Block.loop_test_codeAt hc) W M
            (productColumnFrame_register _ _ _ (by decide)) (digitScratch_bound hB (by omega)) hm hdata.one
      have hRdata := hdata.frame hx hy (ht.weaken Finset.subset_union_right).outside
      have hRi : R (ar 320) = i := by simp [R, Finsupp.update_apply, ar_eq_ar, hi]
      have hRj : R (ar 323) = j := by simp [R, Finsupp.update_apply, ar_eq_ar, hj]
      have hRb : R (ar 322) = digit (xs[i]?.getD false) := by simp [R, Finsupp.update_apply, ar_eq_ar, hb]
      have hRc : R (ar 324) = carry := by simp [R, Finsupp.update_apply, ar_eq_ar, hcarry]
      have hRd : DigitsAt 1 zs f R := by
        intro k hk
        simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hd k hk
      obtain ⟨nb, S, hnb, ht1, hSj, hSc, hSd⟩ := product_column_trace w _ p B vp vq f n i j carry C
        (Block.loop_body_codeAt hc) xs ys zs R hRdata hz hRi hRj hRb hRc hc1 hRd hx hy hjn
        (by omega) hw hw4 (ht.bound hm) hB ha
      let total := digit (xs[i]?.getD false) * digit (ys[j]?.getD false) + digit zs[i + j] + carry
      let us := zs.set (i + j) (decide (total % 2 = 1))
      have hbal' : bitsToNat us + 2 ^ (i + (j + 1)) * (total / 2) =
          bitsToNat (xs.take i) * bitsToNat ys + digit (xs[i]?.getD false) * 2 ^ i * bitsToNat (ys.take (j + 1)) :=
        schoolbook_digit_balance xs ys zs i j carry (by omega) hbal
      have htail' : ∀ k (hk : k < us.length), i + ys.length ≤ k → us[k] = false := by
        intro k hk hhigh
        have hki : k ≠ i + j := by omega
        simpa [us, List.getElem_set_ne (Ne.symm hki)] using htail k (by simpa [us] using hk) hhigh
      have hSdata := hRdata.frame hx hy (ht1.weaken Finset.subset_union_right).outside
      obtain ⟨nt, N, vs, c, hnt, ht2, hvs, hcn, hNc, hNd, hbalN, htailN⟩ := ih (j + 1) S us (total / 2)
        (by omega) hSdata (by simp [us, hz])
        ((ht1.outside _ (productColumnFrame_off_register (by decide))).trans hRi) hSj
        ((ht1.outside _ (productColumnFrame_off_register (by decide))).trans hRb) hSc
        (schoolbook_carry_bound _ _ _ _ hc1) hSd hbal' htail' (ht1.bound (ht.bound hm))
      exact ⟨2 + (nb + 1) + nt, N, vs, c, by omega,
        (Block.loop_round_trace hc ht (by simp [R]) (ht.bound hm) ht1).trans ht2,
        hvs, hcn, hNc, hNd, hbalN, htailN⟩

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
