import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductColumns

/-! Store the final carry in the fresh high column, then advance the row. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem product_row_finish_trace (w p q B vp vq f n i carry : ℕ) (C : Program)
    (hc : CallCodeAt C p (productRowFinish.code p q)) (xs ys zs : List Bool) (M : Memory)
    (hdata : ProductData xs ys vp vq f M) (hz : zs.length = n)
    (hi : M (ar 320) = i) (hcarry : M (ar 324) = carry) (hc1 : carry ≤ 1)
    (hd : DigitsAt 1 zs f M) (hin : i + ys.length < n)
    (hw : f + n < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + n) ≤ B) :
    ∃ N, Trace w C B (productRowFrame f n) p M 8 q N ∧ N (ar 320) = i + 1 ∧
      DigitsAt 1 (zs.set (i + ys.length) (decide (carry = 1))) f N := by
  let W := productRowFrame f n
  have h327 : ar 327 ∈ W := Finset.mem_union_right _ (productColumnFrame_register _ _ _ (by decide))
  let is : Program := [.add (ar 327) (ar 320) (ar (len 1)), .add (ar 327) (ar (ptr 2)) (ar 327)]
  have hdet : is.Deterministic := by simp [is, Program.Deterministic]
  have hc' : CallCodeAt C p ((atomicSeq is hdet ⋙ store 327 1 324 ⋙ inc 320).code p q) := by
    simpa only [productRowFinish, is, atomicSeq, add, Block.seq, List.append_assoc, Nat.add_assoc] using hc
  have ht0 := atomicSeq_trace w p _ B C is hdet (by simp [is]) (Block.codeAt_left hc') ({ar 327} : Finset ℕ)
    (by intro z hz; simp only [is, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [Direct]) (by simp [one_ne_ar])
    (by intro a ha; have := Finset.mem_singleton.mp ha; subst a; exact digitScratch_bound hB (by omega)) M hm hdata.one
  let R := M.update (ar 327) (f + (i + ys.length))
  have he : directMemory w M is = R := by
    have hw0 : i + ys.length < 2 ^ w := by omega
    have hw1 : f + (i + ys.length) < 2 ^ w := by omega
    simp [is, R, directMemory, Instr.exec, Finsupp.update_apply, ar_eq_ar, hi,
      show ptr 2 ≠ 327 by decide, hdata.rightLen, hdata.outPtr,
      Nat.mod_eq_of_lt hw0, Nat.mod_eq_of_lt hw1]
  rw [he] at ht0
  have ht0' := ht0.weaken (Finset.singleton_subset_iff.mpr h327)
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, hdata.one]
  have hRc : R (ar 324) = carry := by simp [R, Finsupp.update_apply, ar_eq_ar, hcarry]
  have hRi : R (ar 320) = i := by simp [R, Finsupp.update_apply, ar_eq_ar, hi]
  have hRd : DigitsAt 1 zs f R := by
    intro j hj
    simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hd j hj
  let S := R.update (laneAddr 1 (f + (i + ys.length))) carry
  have hc1 := Block.codeAt_right (a := atomicSeq is hdet) hc'
  have ht1 : Trace w C B W (p + 4) R 2 (p + 4 + 2) S := by
    simpa only [show R (ar 327) = f + (i + ys.length) by simp [R], hRc,
      atomicSeq_length is hdet (by simp [is]), is, List.length_cons, List.length_nil,
      Nat.reduceMul, store_length] using store_trace w _ _ B 327 1 324 C (Block.codeAt_left hc1) W R
      (by decide) (by simp [R]; exact Finset.mem_union_right _ (productColumnFrame_data hin))
      (by simp [R]; dsimp [laneAddr]; omega) (ht0.bound hm) hRo
  have hSo : S oneReg = 1 := (ht1.weaken (productRowFrame_sub f n)).outside _ (arithFrame_off_one _ _)
    |>.trans hRo
  have hSi : S (ar 320) = i := by simp [S, Finsupp.update_apply, ar_ne_lane, hRi]
  have ht2 := inc_trace w _ q B 320 C (Block.codeAt_right hc1) W S (Finset.mem_union_left _ (by simp))
    (digitScratch_bound hB (by omega)) (ht1.bound (ht0.bound hm)) hSo (by rw [hSi]; omega)
  have hdigit : digit (decide (carry = 1)) = carry := by
    rcases (show carry = 0 ∨ carry = 1 by omega) with rfl | rfl <;> rfl
  refine ⟨_, (ht0'.trans ht1).trans ht2, by simp [Finsupp.update_apply, hSi], ?_⟩
  have hSd := digits_set_update zs f (i + ys.length) (decide (carry = 1)) R hRd
  rw [hdigit] at hSd
  intro j hj
  simpa only [S, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm, ite_false] using hSd j hj

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
