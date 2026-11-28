import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileZeroFill
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductDigits
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileGetDigit

/-! Product allocation, every initial zero, and the outer-loop counter. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def productSetup : Block := add 319 (len 0) (len 1) ⋙ inc 319 ⋙ allocate 2 319 ⋙ zeroFill 2 ⋙ set 320 0

theorem zeroFillFrame_sub_arith (f n : ℕ) : zeroFillFrame f n ⊆ arithFrame f n := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals exact Finset.mem_union_right _ (digitScratch_mem (by omega))
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_data (Finset.mem_Ico.mp hi)))

theorem product_setup_trace (w p q B f nx ny : ℕ) (C : Program)
    (hc : CallCodeAt C p (productSetup.code p q)) (M : Memory)
    (hx : M (ar (len 0)) = nx) (hy : M (ar (len 1)) = ny)
    (hf : M (ar 112) = f) (ho : M oneReg = 1)
    (hw : f + (nx + ny + 1) < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 344 < B)
    (ha : 3 * (f + (nx + ny + 1)) ≤ B) :
    ∃ N, Trace w C B (arithFrame f (nx + ny + 1)) p M (9 * (nx + ny + 1) + 20) q N ∧
      N (ar (ptr 2)) = f ∧ N (ar (len 2)) = nx + ny + 1 ∧
      N (ar 112) = f + (nx + ny + 1) ∧ N (ar 320) = 0 ∧
      DigitsAt 1 (List.replicate (nx + ny + 1) false) f N := by
  let n := nx + ny + 1
  let W := arithFrame f n
  let is : Program := [.add (ar 319) (ar (len 0)) (ar (len 1)), .add (ar 319) (ar 319) oneReg]
  have hd : is.Deterministic := by simp [is, Program.Deterministic]
  have ht0 := atomicSeq_trace w p (p + 4) B C is hd (by simp [is]) (Block.codeAt_pair hc) ({ar 319} : Finset ℕ)
    (by intro i hi; simp only [is, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> simp [Direct])
    (by simp [one_ne_ar])
    (by intro a ha; have he := Finset.mem_singleton.mp ha; subst a; exact digitScratch_bound hB (by omega)) M hm ho
  let R := M.update (ar 319) n
  have he0 : directMemory w M is = R := by
    have hn : n < 2 ^ w := by dsimp [n]; omega
    have hxy : nx + ny < 2 ^ w := by omega
    simp [is, R, directMemory, Instr.exec, Finsupp.update_apply, ar_eq_ar, hx, hy, one_ne_ar, ho,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hxy, n]
  rw [he0] at ht0
  replace ht0 := ht0.weaken (show ({ar 319} : Finset ℕ) ⊆ W from by
    intro a ha
    have he := Finset.mem_singleton.mp ha
    subst a
    exact arithFrame_register _ _ _ (by omega))
  have hRo : R oneReg = 1 := (ht0.outside _ (arithFrame_off_one _ _)).trans ho
  have hc1 := Block.codeAt_right (Block.codeAt_right hc)
  let S := ((R.update (ar (ptr 2)) f).update (ar (len 2)) n).update (ar 112) (f + n)
  have ht1 : Trace w C B W (p + 4) R 6 (p + 4 + (allocate 2 319).length) S := by
    exact allocate_trace w _ _ B 2 319 f n C (Block.codeAt_left hc1) W R (by decide) (by decide)
      (by simp [W, arithFrame, literalFrame, literalWrites])
      ⟨digitScratch_bound hB (by decide), digitScratch_bound hB (by decide), digitScratch_bound hB (by decide)⟩
      (by simp [R, Finsupp.update_apply, ar_eq_ar, hf]) (by simp [R]) hRo hw (ht0.bound hm)
  have hSo : S oneReg = 1 := (ht1.outside _ (arithFrame_off_one _ _)).trans hRo
  have hc2 := Block.codeAt_right hc1
  obtain ⟨T, ht2, hTd⟩ := zero_fill_trace w _ _ B 2 f n C (Block.codeAt_left hc2) S (by decide)
    (by simp [S, Finsupp.update_apply, ar_eq_ar, ptr, len]) (by simp [S, Finsupp.update_apply, ar_eq_ar, len])
    hSo hw (by omega) (ht1.bound (ht0.bound hm)) (digitScratch_bound hB (by omega)) ha
  have ht2' := ht2.weaken (zeroFillFrame_sub_arith f n)
  have hTo : T oneReg = 1 := (ht2'.outside _ (arithFrame_off_one _ _)).trans hSo
  have ht3 := set_trace w _ q B 320 0 C (Block.codeAt_right hc2) W T
    (Finset.mem_union_right _ (digitScratch_mem (by omega))) (digitScratch_bound hB (by omega))
    (ht2.bound (ht1.bound (ht0.bound hm))) hTo (by positivity)
  refine ⟨T.update (ar 320) 0, ?_, ?_, ?_, ?_, by simp, ?_⟩
  · convert ((ht0.trans ht1).trans ht2').trans ht3 using 1
    all_goals first | rfl | (simp only [is, List.length_cons, List.length_nil]; dsimp only [n]; omega)
  · simp only [Finsupp.update_apply, ar_eq_ar, ptr, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ite_false]
    rw [ht2.outside _ (zeroFillFrame_off_register (Or.inl (by decide)))]
    simp [S, Finsupp.update_apply, ar_eq_ar, ptr, len]
  · simp only [Finsupp.update_apply, ar_eq_ar, len, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ite_false]
    rw [ht2.outside _ (zeroFillFrame_off_register (Or.inl (by decide)))]
    simp [S, Finsupp.update_apply, ar_eq_ar, len, n]
  · simp only [Finsupp.update_apply, ar_eq_ar, Nat.reduceEqDiff, ite_false]
    rw [ht2.outside _ (zeroFillFrame_off_register (Or.inl (by omega)))]
    simp [S, n]
  · intro i hi
    simpa only [Finsupp.update_apply, (ar_ne_lane 320 1 (f + i) (by decide)).symm, ite_false] using hTd i hi

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
