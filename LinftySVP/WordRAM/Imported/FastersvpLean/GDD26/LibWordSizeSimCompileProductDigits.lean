import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithDigits

/-! Value invariants for the in-place schoolbook multiplication rows. -/
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open FasterSVP.GDD26.Lib.Binary

theorem digit_array_set_balance (xs : List Bool) (i : ℕ) (hi : i < xs.length) (b : Bool) :
    bitsToNat (xs.set i b) + 2 ^ i * digit xs[i] = bitsToNat xs + 2 ^ i * digit b := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
      cases i with
      | zero => simp [bitsToNat, digit]; omega
      | succ i =>
          have hi' : i < xs.length := by simpa using hi
          have h := ih i hi'
          change (if a then 1 else 0) + 2 * bitsToNat (xs.set i b) + 2 ^ (i + 1) * digit xs[i] =
            (if a then 1 else 0) + 2 * bitsToNat xs + 2 ^ (i + 1) * digit b
          rw [Nat.pow_succ]
          nlinarith only [h]

theorem schoolbook_carry_bound (a b r : Bool) (carry : ℕ) (hc : carry ≤ 1) :
    (digit a * digit b + digit r + carry) / 2 ≤ 1 := by
  have hr := digit_le_one r
  have hab : digit a * digit b ≤ 1 := by cases a <;> cases b <;> decide
  omega

theorem schoolbook_digit_balance (xs ys zs : List Bool) (i j carry : ℕ)
    (hij : i + j < zs.length)
    (hbal : bitsToNat zs + 2 ^ (i + j) * carry =
      bitsToNat (xs.take i) * bitsToNat ys + digit (xs[i]?.getD false) * 2 ^ i * bitsToNat (ys.take j)) :
    let total := digit (xs[i]?.getD false) * digit (ys[j]?.getD false) + digit zs[i + j] + carry
    bitsToNat (zs.set (i + j) (decide (total % 2 = 1))) + 2 ^ (i + (j + 1)) * (total / 2) =
      bitsToNat (xs.take i) * bitsToNat ys + digit (xs[i]?.getD false) * 2 ^ i * bitsToNat (ys.take (j + 1)) := by
  intro total
  have hs := digit_array_set_balance zs (i + j) hij (decide (total % 2 = 1))
  rw [digit_mod_two] at hs
  have hd := congrArg (fun n => 2 ^ (i + j) * n) (Nat.mod_add_div total 2)
  rw [prefix_value_step, Nat.pow_add 2 i (j + 1), Nat.pow_succ]
  rw [Nat.pow_add 2 i j] at hs hd hbal
  dsimp only [total] at hs hd ⊢
  nlinarith only [hs, hd, hbal]

theorem schoolbook_row_finish (xs ys zs : List Bool) (i carry : ℕ)
    (hi : i + ys.length < zs.length) (hc : carry ≤ 1) (hz : zs[i + ys.length] = false)
    (hbal : bitsToNat zs + 2 ^ (i + ys.length) * carry =
      bitsToNat (xs.take i) * bitsToNat ys + digit (xs[i]?.getD false) * 2 ^ i * bitsToNat ys) :
    bitsToNat (zs.set (i + ys.length) (decide (carry = 1))) = bitsToNat (xs.take (i + 1)) * bitsToNat ys := by
  have hs := digit_array_set_balance zs (i + ys.length) hi (decide (carry = 1))
  have hd : digit (decide (carry = 1)) = carry := by
    have he : carry = 0 ∨ carry = 1 := by omega
    rcases he with rfl | rfl <;> rfl
  rw [hz, show digit false = 0 from rfl, hd, Nat.mul_zero, Nat.add_zero] at hs
  rw [prefix_value_step]
  nlinarith only [hs, hbal]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
