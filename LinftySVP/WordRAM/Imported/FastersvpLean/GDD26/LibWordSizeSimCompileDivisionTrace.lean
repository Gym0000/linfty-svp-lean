import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionSetup
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionLoop
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionFinish

/-! Setup, every physical restoring round, and either final result. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_positive_trace (remainder : Bool) (w p q B vx vy f : ℕ) (C : Program)
    (hc : CallCodeAt C p ((divisionSetup ⋙ divisionLoop ⋙
      (if remainder then assign 2 20 else normalize 2)).code p q)) (xs ys : List Bool) (M : Memory)
    (hp : M (ar (ptr 0)) = vx) (hn : M (ar (len 0)) = xs.length) (hd : DigitsAt 1 xs vx M)
    (hyp : M (ar (ptr 1)) = vy) (hyn : M (ar (len 1)) = ys.length) (hyd : DigitsAt 1 ys vy M)
    (hx : vx + xs.length ≤ f) (hy : vy + ys.length ≤ f)
    (hf : M (ar 112) = f) (h2 : M (ar 137) = 2) (ho : M oneReg = 1) (hypos : 0 < bitsToNat ys)
    (hw : f + longAllocation (xs.length + ys.length + 1) < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + longAllocation (xs.length + ys.length + 1)) ≤ B) :
    let n := xs.length + ys.length + 1
    ∃ nt N v, nt ≤ 128 * n ^ 3 + 38 ∧ Trace w C B (longFrame f n) p M nt q N ∧
      N (ar (ptr 2)) = v ∧ N (ar (len 2)) = (divisionResult remainder xs ys).length ∧
      f ≤ N (ar 112) ∧ N (ar 112) ≤ f + longAllocation n ∧
      DigitsAt 1 (divisionResult remainder xs ys) v N ∧ v + (divisionResult remainder xs ys).length ≤ N (ar 112) := by
  let n := xs.length + ys.length + 1
  let F := f + longAllocation n
  change f + longAllocation n < 2 ^ w at hw
  change 3 * (f + longAllocation n) ≤ B at ha
  have halloc : xs.length + xs.length * (2 * ys.length + 3) ≤ longAllocation n := by
    dsimp [longAllocation, n]; nlinarith
  have hxl : xs.length ≤ longAllocation n := by nlinarith only [halloc]
  have hnx : xs.length ≤ n := by dsimp [n]; omega
  have hny : ys.length ≤ n := by dsimp [n]; omega
  obtain ⟨R, ht0, hRdata, hRi, hRf, hRp, hRn, hRd⟩ := division_setup_trace w p _ B vx vy f C
    (Block.codeAt_left hc) xs ys M hp hn hd hyp hyn hyd hx hy hf h2 ho (by omega) hm hB (by omega)
  have hsub : arithFrame f xs.length ∪ literalFrame 20 (f + xs.length) 0 ⊆ longFrame f n := by
    apply Finset.union_subset
    · exact (arithFrame_length_mono hxl).trans Finset.subset_union_left
    · exact (divisionLoopFrame_literal (f := f) (F := F) (by simp) (by omega) (by dsimp [F]; omega)).trans
        (divisionLoopFrame_sub_long f n)
  have ht0' := ht0.weaken hsub
  have hzero (m : ℕ) : bitsToNat (List.replicate m false) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, bitsToNat, ih]
  have hc1 := Block.codeAt_right (a := divisionSetup) hc
  obtain ⟨nl, S, qs, rs, vr, hnl, ht1, hSdata, hqlen, hQd, hQv, hSp, hSn, hSd, hcan, hrlen, hRv,
      hspan, hlo, hhi⟩ := division_loop_trace w _ _ B vx vy f F C (Block.codeAt_left hc1) xs ys hx hy hypos
    hw hw4 hB ha xs.length R (List.replicate xs.length false) [] (f + xs.length) (f + xs.length)
      le_rfl hRdata hRi (by simp) hRd (by intro j hj hh; simp) (by simp [hzero, bitsToNat])
      hRp (by simpa using hRn) (by intro j hj; simp at hj) rfl (by simp) (by simp [bitsToNat])
      (by simp) hRf le_rfl (by dsimp [F]; omega) (ht0.bound hm)
  have ht1' := ht1.weaken (divisionLoopFrame_sub_long f n)
  have hSF : S (ar 112) ≤ F := hhi.trans (by dsimp [F]; omega)
  obtain ⟨nf, N, v, hnf, ht2, hNp, hNn, hNf, hNd, hv⟩ := division_finish_trace remainder w _ q B f n vr C
    (Block.codeAt_right (a := divisionLoop) hc1) xs ys qs rs S hSdata.outPtr hSdata.outLen hqlen hQd hQv
    hSp hSn hSd hcan hRv hspan hlo (hSF.trans_lt hw) hSdata.one (ht1.bound (ht0.bound hm)) hB
  refine ⟨9 * xs.length + 21 + nl + nf, N, v, ?_, (ht0'.trans ht1').trans ht2, hNp, hNn,
    by rw [hNf]; omega, by rw [hNf]; exact hSF, hNd, hv⟩
  have hn2 : 2 ≤ n := by
    have hyne : ys ≠ [] := by intro he; simp [he, bitsToNat] at hypos
    have := List.length_pos_iff.mpr hyne
    dsimp [n]; omega
  have hmul : ys.length * xs.length ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hny hnx
  have htwo : 2 * n ^ 2 ≤ n ^ 3 := by
    calc
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn2
      _ = _ := by ring
  have hfour : 4 * n ≤ n ^ 3 := by
    have hsq : 4 ≤ n ^ 2 := by nlinarith only [hn2]
    calc
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_right _ hsq
      _ = _ := by ring
  change _ ≤ 128 * n ^ 3 + 38
  nlinarith only [hnl, hnf, hmul, hnx, htwo, hfour]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
