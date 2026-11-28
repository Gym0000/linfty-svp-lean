import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileShiftFrame

/-! Allocate the shifted remainder and write its incoming low bit. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem shift_setup_trace (w p q B f n : ℕ) (b : Bool) (C : Program)
    (hc : CallCodeAt C p (shiftSetup.code p q)) (M : Memory)
    (hn : M (ar (len 20)) = n) (hf : M (ar 112) = f) (hb : M (ar 342) = digit b)
    (ho : M oneReg = 1) (hw : f + (n + 1) < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + (n + 1)) ≤ B) :
    ∃ N, Trace w C B (shiftFrame f n) p M 18 q N ∧
      N (ar (ptr 21)) = f ∧ N (ar (len 21)) = n + 1 ∧ N (ar 112) = f + (n + 1) ∧
      N (ar 332) = 0 ∧ N (ar 331) = f + 1 ∧ N (laneAddr 1 f) = digit b := by
  let W := shiftFrame f n
  have hreg (j : ℕ) (hj : 300 ≤ j ∧ j ≤ 335) : ar j ∈ W := Finset.mem_union_right _ (shiftScratch_mem hj)
  let is : Program := [.load (ar 330) (ar 330) 0 (ar (len 20)), .add (ar 330) (ar 330) oneReg]
  have hdet : is.Deterministic := by simp [is, Program.Deterministic]
  have ht0 := atomicSeq_trace w p (p + 4) B C is hdet (by simp [is]) (Block.codeAt_pair hc) ({ar 330} : Finset ℕ)
    (by intro z hz; simp only [is, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [Direct]) (by simp [one_ne_ar])
    (by intro a ha; have he := Finset.mem_singleton.mp ha; subst a; exact digitScratch_bound hB (by omega)) M hm ho
  let R := M.update (ar 330) (n + 1)
  have he : directMemory w M is = R := by
    simp [is, R, directMemory, Instr.exec, Finsupp.update_apply, ar_eq_ar, hn, one_ne_ar, ho,
      Nat.mod_eq_of_lt (show n + 1 < 2 ^ w by omega)]
  rw [he] at ht0
  have ht0' := ht0.weaken (Finset.singleton_subset_iff.mpr (hreg _ (by omega)))
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
  have hc1 := Block.codeAt_right (a := inc 330) (Block.codeAt_right (a := mov 330 (len 20)) hc)
  let S := ((R.update (ar (ptr 21)) f).update (ar (len 21)) (n + 1)).update (ar 112) (f + (n + 1))
  have ht1 : Trace w C B W (p + 4) R 6 (p + 4 + 6) S :=
    allocate_trace w _ _ B 21 330 f (n + 1) C (Block.codeAt_left hc1) W R (by decide) (by decide)
      (by simp [W, shiftFrame, literalFrame, literalWrites])
      ⟨digitScratch_bound hB (by decide), digitScratch_bound hB (by decide), digitScratch_bound hB (by decide)⟩
      (by simp [R, Finsupp.update_apply, ar_eq_ar, hf]) (by simp [R]) hRo hw (ht0.bound hm)
  have hSo : S oneReg = 1 := by simp [S, Finsupp.update_apply, one_ne_ar, hRo]
  have hSb : S (ar 342) = digit b := by simp [S, R, Finsupp.update_apply, ar_eq_ar, ptr, len, hb]
  have hc2 := Block.codeAt_right (a := allocate 21 330) hc1
  let T := S.update (ar 331) f
  have ht2 : Trace w C B W (p + 4 + 6) S 2 (p + 4 + 6 + 2) T := by
    simpa only [show S (ar (ptr 21)) = f by simp [S, Finsupp.update_apply, ar_eq_ar, ptr, len],
      mov_length, inc_length, show (allocate 21 330).length = 6 from rfl]
      using mov_trace w _ _ B 331 (ptr 21) C (Block.codeAt_left hc2) W S (hreg _ (by omega))
        (digitScratch_bound hB (by omega)) (ht1.bound (ht0.bound hm)) hSo
  have hTo : T oneReg = 1 := by simp [T, Finsupp.update_apply, one_ne_ar, hSo]
  have hTb : T (ar 342) = digit b := by simp [T, Finsupp.update_apply, ar_eq_ar, hSb]
  have hc3 := Block.codeAt_right (a := mov 331 (ptr 21)) hc2
  let U := T.update (laneAddr 1 f) (digit b)
  have ht3 : Trace w C B W (p + 4 + 6 + 2) T 2 (p + 4 + 6 + 2 + 2) U := by
    simpa only [show T (ar 331) = f by simp [T], hTb, store_length,
      mov_length, inc_length, show (allocate 21 330).length = 6 from rfl] using
      store_trace w _ _ B 331 1 342 C (Block.codeAt_left hc3) W T (by decide)
        (by simp [T]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_data (by omega))))
        (by simp [T]; dsimp [laneAddr]; omega) (ht2.bound (ht1.bound (ht0.bound hm))) hTo
  have hUo : U oneReg = 1 := (ht3.outside _ (shiftFrame_off_one _ _)).trans hTo
  have hUp : U (ar 331) = f := by simp [U, T, Finsupp.update_apply, ar_ne_lane]
  have hc4 := Block.codeAt_right (a := store 331 1 342) hc3
  have ht4 := inc_trace w _ _ B 331 C (Block.codeAt_left hc4) W U (hreg _ (by omega))
    (digitScratch_bound hB (by omega)) (ht3.bound (ht2.bound (ht1.bound (ht0.bound hm)))) hUo (by rw [hUp]; omega)
  let V := U.update (ar 331) (f + 1)
  simp only [hUp] at ht4
  have ht5 := set_trace w _ q B 332 0 C (Block.codeAt_right hc4) W V (hreg _ (by omega))
    (digitScratch_bound hB (by omega)) (ht4.bound (ht3.bound (ht2.bound (ht1.bound (ht0.bound hm)))))
    (by simp [V, Finsupp.update_apply, one_ne_ar, hUo]) (by positivity)
  refine ⟨_, ((((ht0'.trans ht1).trans ht2).trans ht3).trans ht4).trans ht5, ?_, ?_, ?_, by simp, ?_, ?_⟩
  all_goals simp [V, U, T, S, Finsupp.update_apply, ar_ne_lane,
    (ar_ne_lane _ 1 _ (by decide)).symm, ar_eq_ar, ptr, len]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
