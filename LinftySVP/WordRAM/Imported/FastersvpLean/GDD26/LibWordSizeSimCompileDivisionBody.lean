import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionTrial
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionDigits
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductColumn

/-! One complete physical restoring division round, including the quotient store. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_body_trace (w p q B vx vy f F g vr i : ℕ) (C : Program)
    (hc : CallCodeAt C p (divisionBody.code p q)) (xs ys rs zs : List Bool) (M : Memory)
    (hdata : DivisionData xs ys vx vy f M) (hi : M (ar 340) = i + 1)
    (hrp : M (ar (ptr 20)) = vr) (hrn : M (ar (len 20)) = rs.length) (hrd : DigitsAt 1 rs vr M)
    (hrr : vr + rs.length ≤ g) (hf : M (ar 112) = g) (hzd : DigitsAt 1 zs f M)
    (hzlen : zs.length = xs.length) (hz : f + xs.length ≤ g)
    (hx : vx + xs.length ≤ f) (hy : vy + ys.length ≤ f) (hin : i < xs.length)
    (hrlen : rs.length ≤ ys.length) (hrval : bitsToNat rs < bitsToNat ys)
    (hroom : g + (2 * ys.length + 3) ≤ F) (hw : F < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * F ≤ B) :
    let trial := divisionTrial (bitsToNat rs) (xs[i]?.getD false)
    let bit := decide (¬trial < bitsToNat ys)
    ∃ nt N v us, nt ≤ 102 * ys.length + 282 ∧ Trace w C B (divisionLoopFrame f F) p M nt q N ∧
      DivisionData xs ys vx vy f N ∧ N (ar 340) = i ∧
      N (ar (ptr 20)) = v ∧ N (ar (len 20)) = us.length ∧ DigitsAt 1 us v N ∧
      normalizeDigits us = us ∧ us.length ≤ ys.length ∧ v + us.length ≤ N (ar 112) ∧
      g ≤ N (ar 112) ∧ N (ar 112) ≤ g + (2 * ys.length + 3) ∧
      bitsToNat us = divisionRemainderStep (bitsToNat rs) (bitsToNat ys) (xs[i]?.getD false) ∧
      DigitsAt 1 (zs.set i bit) f N := by
  intro trial bit
  let W := divisionLoopFrame f F
  let ts := normalizeDigits ((xs[i]?.getD false) :: rs)
  have htlen : ts.length ≤ rs.length + 1 := normalizeDigits_length _
  have htval : bitsToNat ts = trial := by simp [ts, trial, normalizeDigits_value, bitsToNat, divisionTrial, digit, Nat.add_comm]
  have htrial := division_trial_bound (bitsToNat rs) (bitsToNat ys) (xs[i]?.getD false) hrval
  obtain ⟨np, R, hnp, ht0, hRdata, hRi, hRp, hRn, hRf, hRd, hRz⟩ := division_trial_trace w p _ B vx vy f F g vr i C
    (Block.codeAt_left hc) xs ys rs zs M hdata hi hrp hrn hrd hrr hf hzd (by omega) hx hy (by omega)
    (by omega) hw hm hB ha
  have hc1 := Block.codeAt_right (a := divisionTrialCode) hc
  let gr := g + (rs.length + 1)
  let limit := max ts.length ys.length + 1
  have hgr : gr + limit ≤ F := by dsimp [gr]; omega
  obtain ⟨nr, S, v, us, hnr, ht1, hSp, hSn, hSb, hSv, hSlo, hShi, hSd, hv, hcan, hlen, hval⟩ :=
    division_reduce_trace w _ _ B g vy gr C (Block.codeAt_left hc1) ts ys R hRp hRn hRd
      hRdata.rightPtr hRdata.rightLen hRdata.rightDigits (by omega) (by omega) hRf hRdata.two hRdata.one
      (by simp [ts, normalizeDigits_eq_bits, bitsToNat_bits]) (by rw [htval]; exact htrial)
      (hgr.trans_lt hw) hw4 (ht0.bound hm) hB ((Nat.mul_le_mul_left 3 hgr).trans ha)
  have ht1' := ht1.weaken (divisionLoopFrame_reduce (f := f) (F := F) (g := gr) (m := limit)
    (by dsimp [gr]; omega) hgr)
  have hSdata := hRdata.frame hx hy ht1'.outside
  have hSi : S (ar 340) = i := (ht1.outside _ (divisionReduceFrame_off_register (by decide))).trans hRi
  have hSz : DigitsAt 1 zs f S := by
    intro k hk
    rw [ht1.outside _ (divisionReduceFrame_off_below (by dsimp [gr]; omega))]
    exact hRz k hk
  have hSbit : S (ar 343) = digit bit := by
    rw [hSb, htval]
    by_cases hl : trial < bitsToNat ys <;> simp [bit, digit, hl]
  have hc2 := Block.codeAt_right (a := divisionReduce) hc1
  let T := S.update (ar 344) (f + i)
  have ht2 : Trace w C B W (p + divisionTrialCode.length + divisionReduce.length) S 2
      (p + divisionTrialCode.length + divisionReduce.length + 2) T := by
    simpa only [hSdata.outPtr, hSi, add_length] using add_trace w _ _ B 344 (ptr 2) 340 C
      (Block.codeAt_left hc2) W S (divisionLoopFrame_scratch _ _ (digitScratch_mem (by omega))) hB
      (ht1.bound (ht0.bound hm)) hSdata.one (by rw [hSdata.outPtr, hSi]; omega)
  have hTo : T oneReg = 1 := by simp [T, Finsupp.update_apply, one_ne_ar, hSdata.one]
  have hTb : T (ar 343) = digit bit := by simp [T, Finsupp.update_apply, ar_eq_ar, hSbit]
  let N := T.update (laneAddr 1 (f + i)) (digit bit)
  have ht3 : Trace w C B W (p + divisionTrialCode.length + divisionReduce.length + 2) T 2 q N := by
    simpa only [show T (ar 344) = f + i by simp [T], hTb, add_length] using
      store_trace w _ q B 344 1 343 C (Block.codeAt_right hc2) W T (by decide)
        (by simp [T]; exact divisionLoopFrame_data (by omega))
        (by simp [T]; dsimp [laneAddr]; omega) (ht2.bound (ht1.bound (ht0.bound hm))) hTo
  have htAll := ((ht0.trans ht1').trans ht2).trans ht3
  have hNf : N (ar 112) = S (ar 112) := by simp [N, T, Finsupp.update_apply, ar_ne_lane, ar_eq_ar]
  refine ⟨np + nr + 2 + 2, N, v, us, ?_, htAll, hdata.frame hx hy htAll.outside,
    ?_, ?_, ?_, ?_, hcan, hlen, by rw [hNf]; exact hv, by rw [hNf]; dsimp [gr] at hSlo; omega,
    by rw [hNf]; dsimp [gr] at hShi; omega, ?_, ?_⟩
  · change nr ≤ 75 * limit + 70 at hnr
    dsimp [limit] at hnr
    omega
  · simp [N, T, Finsupp.update_apply, ar_ne_lane, ar_eq_ar, hSi]
  · simpa [N, T, Finsupp.update_apply, ar_ne_lane, ar_eq_ar, ptr] using hSp
  · simpa [N, T, Finsupp.update_apply, ar_ne_lane, ar_eq_ar, len] using hSn
  · intro k hk
    have hne : laneAddr 1 (v + k) ≠ laneAddr 1 (f + i) := by
      dsimp [laneAddr]; omega
    simpa [N, T, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm, hne] using hSd k hk
  · simpa only [htval, divisionRemainderStep] using hval
  · have hTz : DigitsAt 1 zs f T := by
      intro k hk
      simpa [T, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hSz k hk
    exact digits_set_update zs f i bit T hTz

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
