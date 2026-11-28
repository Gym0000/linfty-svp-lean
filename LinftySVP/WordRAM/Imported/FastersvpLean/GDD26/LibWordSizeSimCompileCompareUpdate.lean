import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSelectTrace

/-! A higher differing digit overrides the previous comparison flag. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def compareUpdate : Block :=
  less 307 305 306 ⋙ branch (ar 307) (set 314 1)
    (less 307 306 305 ⋙ branch (ar 307) (set 314 0) (raw [] (by simp [Program.Deterministic])))

def compareUpdateFrame : Finset ℕ := {ar 307, ar 314}

theorem compare_update_trace (w p q B : ℕ) (C : Program)
    (hc : CallCodeAt C p (compareUpdate.code p q)) (M : Memory)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1) (hB : ar 344 < B) (hw : 1 < 2 ^ w) :
    ∃ n N, n ≤ 9 ∧ Trace w C B compareUpdateFrame p M n q N ∧
      N (ar 314) = if M (ar 305) < M (ar 306) then 1
        else if M (ar 306) < M (ar 305) then 0 else M (ar 314) := by
  let R := M.update (ar 307) (if M (ar 305) < M (ar 306) then 1 else 0)
  have ht0 : Trace w C B compareUpdateFrame p M 2 (p + 2) R :=
    less_trace w p _ B 307 305 306 C (Block.codeAt_left hc) _ M
      (by simp [compareUpdateFrame]) (digitScratch_bound hB (by omega)) hm ho
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
  have hcb := Block.codeAt_right (a := less 307 305 306) hc
  by_cases ha : M (ar 305) < M (ar 306)
  · have ht1 := set_trace w _ q B 314 1 C (Block.branch_yes_codeAt hcb)
      compareUpdateFrame R (by simp [compareUpdateFrame]) (digitScratch_bound hB (by omega))
      (ht0.bound hm) hRo hw
    refine ⟨5, _, by omega, ht0.trans (Block.branch_yes_trace hcb
      (show R (ar 307) ≠ 0 by simp [R, ha]) (ht0.bound hm) ht1), ?_⟩
    simp [ha]
  · have hcn := Block.branch_no_codeAt hcb
    have ht1 := less_trace w _ _ B 307 306 305 C (Block.codeAt_left hcn)
      compareUpdateFrame R (by simp [compareUpdateFrame]) (digitScratch_bound hB (by omega))
      (ht0.bound hm) hRo
    let S := R.update (ar 307) (if R (ar 306) < R (ar 305) then 1 else 0)
    have ht2 := branch_set_trace w _ q B (ar 307) 314 0 C (Block.codeAt_right hcn)
      compareUpdateFrame S (by simp [compareUpdateFrame]) (digitScratch_bound hB (by omega))
      (ht1.bound (ht0.bound hm)) (by simp [S, Finsupp.update_apply, one_ne_ar, hRo]) (by positivity)
    refine ⟨9, _, le_rfl, ht0.trans (Block.branch_no_trace hcb
      (show R (ar 307) = 0 by simp [R, ha]) hRo (ht0.bound hm) (ht1.trans ht2)), ?_⟩
    by_cases hb : M (ar 306) < M (ar 305) <;>
      simp [S, R, Finsupp.update_apply, ar_eq_ar, ha, hb]

theorem prefix_value_step (xs : List Bool) (i : ℕ) :
    bitsToNat (xs.take (i + 1)) = bitsToNat (xs.take i) + 2 ^ i * digit (xs[i]?.getD false) := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [bitsToNat, digit]
  | succ i ih =>
      cases xs with
      | nil => simp [bitsToNat, digit]
      | cons b bs =>
          cases b <;> simp only [List.take_succ_cons, List.getElem?_cons_succ, bitsToNat,
            Bool.false_eq_true, ↓reduceIte, Nat.pow_succ] at * <;> rw [ih bs] <;> ring

theorem comparison_digit_step (a b r : ℕ) (x y : Bool) (ha : a < r) (hb : b < r) :
    (if a + r * digit x < b + r * digit y then 1 else 0) =
      (if digit x < digit y then 1 else if digit y < digit x then 0 else if a < b then 1 else 0) := by
  cases x <;> cases y <;> simp only [digit, Bool.false_eq_true,
    ↓reduceIte, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> split_ifs <;> omega

theorem comparison_prefix_step (xs ys : List Bool) (i : ℕ) :
    (if bitsToNat (xs.take (i + 1)) < bitsToNat (ys.take (i + 1)) then 1 else 0) =
      (if digit (xs[i]?.getD false) < digit (ys[i]?.getD false) then 1
       else if digit (ys[i]?.getD false) < digit (xs[i]?.getD false) then 0
       else if bitsToNat (xs.take i) < bitsToNat (ys.take i) then 1 else 0) := by
  rw [prefix_value_step, prefix_value_step]
  apply comparison_digit_step
  all_goals
    exact (bitsToNat_lt_radix _).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp only [List.length_take]; omega))

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
