import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileShiftFrame

/-! One physical copy round of the restoring division shift. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem shift_copy_body_trace (w p q B src f n i : ℕ) (C : Program)
    (hc : CallCodeAt C p (shiftCopyBody.code p q)) (M : Memory)
    (hp : M (ar (ptr 20)) = src) (hi : M (ar 332) = i) (hd : M (ar 331) = f + 1 + i)
    (hin : i < n) (hsw : src + n < 2 ^ w) (hw : f + 1 + n < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + 1 + n) ≤ B) (ho : M oneReg = 1) :
    ∃ N, Trace w C B (shiftCopyFrame f n) p M 10 q N ∧ N (ar 332) = i + 1 ∧
      N (ar 331) = f + 1 + (i + 1) ∧
      N (laneAddr 1 (f + 1 + i)) = M (laneAddr 1 (src + i)) ∧
      (∀ k, k ≠ i → N (laneAddr 1 (f + 1 + k)) = M (laneAddr 1 (f + 1 + k))) := by
  let W := shiftCopyFrame f n
  let b := M (laneAddr 1 (src + i))
  let R := (M.update (ar 334) (src + i)).update (ar 335) b
  let is : Program := [.add (ar 334) (ar (ptr 20)) (ar 332), .load (ar 335) (ar 334) 3 1]
  have hdet : is.Deterministic := by simp [is, Program.Deterministic]
  have ht0 : Trace w C B W p M 4 (p + 4) R := by
    have ht := atomicSeq_trace w p (p + 4) B C is hdet (by simp [is]) (Block.codeAt_pair hc)
      ({ar 334, ar 335} : Finset ℕ)
      (by intro z hz; simp only [is, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> simp [Direct]) (by simp [one_ne_ar])
      (by intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> exact digitScratch_bound hB (by omega)) M hm ho
    have he : directMemory w M is = R := by
      have hne : 3 * (src + i) + 1 ≠ ar 334 := by dsimp [ar, laneAddr]; omega
      have hwi : src + i < 2 ^ w := by omega
      simp [is, R, b, directMemory, Instr.exec, Finsupp.update_apply, hp, hi, Nat.mod_eq_of_lt hwi, laneAddr, hne]
    rw [he] at ht
    exact ht.weaken (by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact shiftCopyFrame_register _ _ _ (by decide))
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
  have hRp : R (ar 331) = f + 1 + i := by simp [R, Finsupp.update_apply, ar_eq_ar, hd]
  have hRi : R (ar 332) = i := by simp [R, Finsupp.update_apply, ar_eq_ar, hi]
  have hc1 := Block.codeAt_right (a := load 335 334 1) (Block.codeAt_right (a := add 334 (ptr 20) 332) hc)
  let S := R.update (laneAddr 1 (f + 1 + i)) b
  have ht1 : Trace w C B W (p + 4) R 2 (p + 4 + 2) S := by
    simpa only [hRp, show R (ar 335) = b by simp [R], add_length, load_length, store_length] using
      store_trace w _ _ B 331 1 335 C (Block.codeAt_left hc1) W R (by decide)
        (by rw [hRp]; exact shiftCopyFrame_data hin)
        (by rw [hRp]; dsimp [laneAddr]; omega) (ht0.bound hm) hRo
  have hSo : S oneReg = 1 := (ht1.outside _ (shiftCopyFrame_off_one _ _)).trans hRo
  have hSp : S (ar 331) = f + 1 + i := by simp [S, Finsupp.update_apply, ar_ne_lane, hRp]
  have hSi : S (ar 332) = i := by simp [S, Finsupp.update_apply, ar_ne_lane, hRi]
  have hc2 := Block.codeAt_right (a := store 331 1 335) hc1
  have ht2 := inc_trace w _ _ B 331 C (Block.codeAt_left hc2) W S
    (shiftCopyFrame_register _ _ _ (by decide)) (digitScratch_bound hB (by omega))
    (ht1.bound (ht0.bound hm)) hSo (by rw [hSp]; omega)
  let T := S.update (ar 331) (f + 1 + i + 1)
  simp only [hSp] at ht2
  have ht3 := inc_trace w _ q B 332 C (Block.codeAt_right hc2) W T
    (shiftCopyFrame_register _ _ _ (by decide)) (digitScratch_bound hB (by omega))
    (ht2.bound (ht1.bound (ht0.bound hm))) (by simp [T, Finsupp.update_apply, one_ne_ar, hSo])
    (by simp [T, Finsupp.update_apply, ar_eq_ar, hSi]; omega)
  refine ⟨_, ((ht0.trans ht1).trans ht2).trans ht3, ?_, ?_, ?_, ?_⟩
  · simp [T, Finsupp.update_apply, ar_eq_ar, hSi]
  · simp [T, Finsupp.update_apply, ar_eq_ar, Nat.add_assoc]
  · simp [T, S, b, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm]
  · intro k hk
    have hne : laneAddr 1 (f + 1 + k) ≠ laneAddr 1 (f + 1 + i) := by dsimp [laneAddr]; omega
    simp [T, S, R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm, hne]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
