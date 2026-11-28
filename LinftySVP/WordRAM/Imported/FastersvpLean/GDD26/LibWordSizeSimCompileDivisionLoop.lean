import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionBody
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionValue

/-! The general physical restoring division loop, inducting over remaining digits. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_loop_trace (w p q B vx vy f F : ℕ) (C : Program)
    (hc : CallCodeAt C p (divisionLoop.code p q)) (xs ys : List Bool)
    (hx : vx + xs.length ≤ f) (hy : vy + ys.length ≤ f) (hd : 0 < bitsToNat ys)
    (hw : F < 2 ^ w) (hw4 : 4 ≤ 2 ^ w) (hB : ar 344 < B) (ha : 3 * F ≤ B) :
    ∀ i M zs rs vr g, i ≤ xs.length → DivisionData xs ys vx vy f M → M (ar 340) = i →
      zs.length = xs.length → DigitsAt 1 zs f M →
      (∀ j (hj : j < zs.length), j < i → zs[j] = false) →
      bitsToNat zs = 2 ^ i * (bitsToNat (xs.drop i) / bitsToNat ys) →
      M (ar (ptr 20)) = vr → M (ar (len 20)) = rs.length → DigitsAt 1 rs vr M →
      normalizeDigits rs = rs → rs.length ≤ ys.length →
      bitsToNat rs = bitsToNat (xs.drop i) % bitsToNat ys → vr + rs.length ≤ g →
      M (ar 112) = g → f + xs.length ≤ g → g + i * (2 * ys.length + 3) ≤ F → usedCells M ≤ B →
      ∃ nt N us vs v, nt ≤ (102 * ys.length + 285) * i + 4 ∧ Trace w C B (divisionLoopFrame f F) p M nt q N ∧
        DivisionData xs ys vx vy f N ∧ us.length = xs.length ∧ DigitsAt 1 us f N ∧
        bitsToNat us = bitsToNat xs / bitsToNat ys ∧
        N (ar (ptr 20)) = v ∧ N (ar (len 20)) = vs.length ∧ DigitsAt 1 vs v N ∧
        normalizeDigits vs = vs ∧ vs.length ≤ ys.length ∧ bitsToNat vs = bitsToNat xs % bitsToNat ys ∧
        v + vs.length ≤ N (ar 112) ∧ g ≤ N (ar 112) ∧ N (ar 112) ≤ g + i * (2 * ys.length + 3) := by
  intro i
  induction i with
  | zero =>
      intro M zs rs vr g hi hdata hindex hzs hzd hzero hq hrp hrn hrd hcan hlen hrval hrr hf hgf hroom hm
      let R := M.update (ar 341) 0
      have ht : Trace w C B (divisionLoopFrame f F) p M 2 (p + 2) R := by
        simpa only [hindex, mov_length] using mov_trace w p _ B 341 340 C (Block.loop_test_codeAt hc) _ M
          (divisionLoopFrame_scratch _ _ (digitScratch_mem (by omega))) (digitScratch_bound hB (by omega)) hm hdata.one
      have hfR : R (ar 112) = g := by simp [R, Finsupp.update_apply, ar_eq_ar, hf]
      refine ⟨4, R, zs, rs, vr, by simp, Block.loop_stop_trace hc ht (by simp [R])
        (by simp [R, Finsupp.update_apply, one_ne_ar, hdata.one]) (ht.bound hm), hdata.frame hx hy ht.outside,
        hzs, ?_, by simpa using hq, ?_, ?_, ?_, hcan, hlen, by simpa using hrval,
        by rw [hfR]; exact hrr, by rw [hfR], by rw [hfR]; simp⟩
      · intro j hj; simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hzd j hj
      · simpa [R, Finsupp.update_apply, ar_eq_ar, ptr] using hrp
      · simpa [R, Finsupp.update_apply, ar_eq_ar, len] using hrn
      · intro j hj; simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hrd j hj
  | succ i ih =>
      intro M zs rs vr g hi hdata hindex hzs hzd hzero hq hrp hrn hrd hcan hlen hrval hrr hf hgf hroom hm
      let R := M.update (ar 341) (i + 1)
      have ht : Trace w C B (divisionLoopFrame f F) p M 2 (p + 2) R := by
        simpa only [hindex, mov_length] using mov_trace w p _ B 341 340 C (Block.loop_test_codeAt hc) _ M
          (divisionLoopFrame_scratch _ _ (digitScratch_mem (by omega))) (digitScratch_bound hB (by omega)) hm hdata.one
      have hRi : R (ar 340) = i + 1 := by simp [R, Finsupp.update_apply, ar_eq_ar, hindex]
      have hRp : R (ar (ptr 20)) = vr := by simpa [R, Finsupp.update_apply, ar_eq_ar, ptr] using hrp
      have hRn : R (ar (len 20)) = rs.length := by simpa [R, Finsupp.update_apply, ar_eq_ar, len] using hrn
      have hRf : R (ar 112) = g := by simp [R, Finsupp.update_apply, ar_eq_ar, hf]
      have hRd : DigitsAt 1 rs vr R := by
        intro j hj; simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hrd j hj
      have hRz : DigitsAt 1 zs f R := by
        intro j hj; simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hzd j hj
      obtain ⟨nb, S, v, vs, hnb, ht1, hSdata, hSi, hSp, hSn, hSd, hScan, hSlen, hSv, hSlo, hShi, hSval, hSz⟩ :=
        division_body_trace w _ p B vx vy f F g vr i C (Block.loop_body_codeAt hc) xs ys rs zs R
          (hdata.frame hx hy ht.outside) hRi hRp hRn hRd hrr hRf hRz hzs hgf hx hy (by omega) hlen
          (by rw [hrval]; exact Nat.mod_lt _ hd) (by nlinarith only [hroom]) hw hw4 (ht.bound hm) hB ha
      let bit := decide (¬divisionTrial (bitsToNat rs) (xs[i]?.getD false) < bitsToNat ys)
      let us := zs.set i bit
      have hus : us.length = xs.length := by simp [us, hzs]
      have hlow : ∀ j (hj : j < us.length), j < i → us[j] = false := by
        intro j hj hji
        simpa [us, List.getElem_set_ne (show i ≠ j by omega)] using hzero j (by simpa [us] using hj) (by omega)
      have hq' : bitsToNat us = 2 ^ i * (bitsToNat (xs.drop i) / bitsToNat ys) := by
        have h := division_quotient_update xs ys zs i (by omega) (hzero i (by omega) (by omega)) hq hd
        simpa only [us, bit, hrval] using h
      have hr' : bitsToNat vs = bitsToNat (xs.drop i) % bitsToNat ys := by
        rw [hSval, hrval, division_remainder_update xs i _ hd]
      obtain ⟨nt, N, qs, rr, v', hnt, ht2, hNdata, hqs, hNd, hqN, hNp, hNn, hNr, hNcan, hNlen, hrN,
          hvN, hloN, hhiN⟩ := ih S us vs v (S (ar 112)) (by omega) hSdata hSi hus hSz hlow hq'
        hSp hSn hSd hScan hSlen hr' hSv rfl (by omega) (by nlinarith only [hroom, hShi]) (ht1.bound (ht.bound hm))
      refine ⟨2 + (nb + 1) + nt, N, qs, rr, v', ?_,
        (Block.loop_round_trace hc ht (by simp [R]) (ht.bound hm) ht1).trans ht2, hNdata, hqs, hNd, hqN,
        hNp, hNn, hNr, hNcan, hNlen, hrN, hvN, by omega, ?_⟩
      · rw [Nat.mul_succ]; omega
      · nlinarith only [hhiN, hShi]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
