import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileBorrowDigits

/-! Digit prefixes for the physical carry and borrow loops. -/
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open FasterSVP.GDD26.Lib.Binary

def arithDigits (subtract : Bool) (xs ys : List Bool) : ℕ → List Bool × ℕ
  | 0 => ([], 0)
  | i + 1 =>
      let r := arithDigits subtract xs ys i
      let t := if subtract then digit (xs[i]?.getD false) + 2 - digit (ys[i]?.getD false) - r.2
        else digit (xs[i]?.getD false) + digit (ys[i]?.getD false) + r.2
      (r.1 ++ [decide (t % 2 = 1)], if subtract then 1 - t / 2 else t / 2)

theorem arithDigits_length (s : Bool) (xs ys : List Bool) (i : ℕ) :
    (arithDigits s xs ys i).1.length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [arithDigits, List.length_append, List.length_singleton, ih]

theorem arithDigits_carry (s : Bool) (xs ys : List Bool) (i : ℕ) :
    (arithDigits s xs ys i).2 ≤ 1 := by
  induction i with
  | zero => simp [arithDigits]
  | succ i ih =>
      have hx := digit_le_one (xs[i]?.getD false)
      have hy := digit_le_one (ys[i]?.getD false)
      cases s <;> simp only [arithDigits, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem arithDigits_sub (xs ys : List Bool) (i : ℕ) :
    arithDigits true xs ys i = borrowDigits xs ys i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [arithDigits, borrowDigits, ih, ↓reduceIte]

theorem arithDigits_add_balance (xs ys : List Bool) (i : ℕ) :
    bitsToNat (arithDigits false xs ys i).1 + 2 ^ i * (arithDigits false xs ys i).2 =
      bitsToNat (xs.take i) + bitsToNat (ys.take i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
      let r := arithDigits false xs ys i
      let t := digit (xs[i]?.getD false) + digit (ys[i]?.getD false) + r.2
      change bitsToNat (r.1 ++ [decide (t % 2 = 1)]) + 2 ^ (i + 1) * (t / 2) = _
      rw [value_snoc, arithDigits_length, digit_mod_two, prefix_value_step, prefix_value_step,
        Nat.pow_succ]
      have ht := congrArg (fun z => 2 ^ i * z) (Nat.mod_add_div t 2)
      change bitsToNat r.1 + 2 ^ i * r.2 = _ at ih
      dsimp [t] at ht ⊢
      nlinarith only [ih, ht]

theorem arithDigits_add_value (xs ys : List Bool) (n : ℕ)
    (hx : xs.length < n) (hy : ys.length < n) :
    bitsToNat (arithDigits false xs ys n).1 = bitsToNat xs + bitsToNat ys := by
  have h := arithDigits_add_balance xs ys n
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h
  have hxv := bitsToNat_lt_radix xs
  have hyv := bitsToNat_lt_radix ys
  have hxpow : 2 ^ xs.length ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hypow : 2 ^ ys.length ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hc : (arithDigits false xs ys n).2 = 0 := by
    by_contra he
    have : 2 ^ n ≤ 2 ^ n * (arithDigits false xs ys n).2 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  simpa only [hc, Nat.mul_zero, Nat.add_zero] using h

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
