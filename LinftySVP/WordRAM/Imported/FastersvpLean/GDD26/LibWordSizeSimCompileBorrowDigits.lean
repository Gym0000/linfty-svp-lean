import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDigitStep
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileCompareUpdate

/-! Prefix semantics of the executable borrow kernel, including underflow. -/
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open FasterSVP.GDD26.Lib.Binary

def borrowDigits (xs ys : List Bool) : ℕ → List Bool × ℕ
  | 0 => ([], 0)
  | i + 1 =>
      let r := borrowDigits xs ys i
      let t := digit (xs[i]?.getD false) + 2 - digit (ys[i]?.getD false) - r.2
      (r.1 ++ [decide (t % 2 = 1)], 1 - t / 2)

theorem borrowDigits_length (xs ys : List Bool) (i : ℕ) :
    (borrowDigits xs ys i).1.length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [borrowDigits, List.length_append, List.length_singleton, ih]

theorem borrowDigits_carry (xs ys : List Bool) (i : ℕ) : (borrowDigits xs ys i).2 ≤ 1 := by
  cases i <;> simp only [borrowDigits] <;> omega

theorem digit_le_one (b : Bool) : digit b ≤ 1 := by cases b <;> simp [digit]

theorem digit_mod_two (t : ℕ) : digit (decide (t % 2 = 1)) = t % 2 := by
  have := Nat.mod_lt t (by decide : 0 < 2)
  simp only [digit, decide_eq_true_eq]
  split_ifs <;> omega

theorem value_snoc (xs : List Bool) (b : Bool) :
    bitsToNat (xs ++ [b]) = bitsToNat xs + 2 ^ xs.length * digit b := by
  induction xs with
  | nil => cases b <;> rfl
  | cons a xs ih =>
      cases a <;> simp only [List.cons_append, bitsToNat, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, Nat.pow_succ] <;> rw [ih] <;> ring

theorem borrowDigits_balance (xs ys : List Bool) (i : ℕ) :
    bitsToNat (xs.take i) + 2 ^ i * (borrowDigits xs ys i).2 =
      bitsToNat (ys.take i) + bitsToNat (borrowDigits xs ys i).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
      let r := borrowDigits xs ys i
      let t := digit (xs[i]?.getD false) + 2 - digit (ys[i]?.getD false) - r.2
      change bitsToNat (xs.take (i + 1)) + 2 ^ (i + 1) * (1 - t / 2) =
        bitsToNat (ys.take (i + 1)) + bitsToNat (r.1 ++ [decide (t % 2 = 1)])
      have hlen : r.1.length = i := borrowDigits_length xs ys i
      rw [prefix_value_step, prefix_value_step, value_snoc, hlen, digit_mod_two]
      have hstep := subtraction_digit_balance (digit (xs[i]?.getD false))
        (digit (ys[i]?.getD false)) r.2 (digit_le_one _) (digit_le_one _) (borrowDigits_carry xs ys i)
      change digit (xs[i]?.getD false) + 2 * (1 - t / 2) =
        digit (ys[i]?.getD false) + r.2 + t % 2 at hstep
      change bitsToNat (xs.take i) + 2 ^ i * r.2 = bitsToNat (ys.take i) + bitsToNat r.1 at ih
      rw [Nat.pow_succ]
      nlinarith only [ih, congrArg (fun z => 2 ^ i * z) hstep]

theorem borrowDigits_value (xs ys : List Bool) (n : ℕ)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n) :
    (if (borrowDigits xs ys n).2 = 0 then bitsToNat (borrowDigits xs ys n).1 else 0) =
      bitsToNat xs - bitsToNat ys := by
  have h := borrowDigits_balance xs ys n
  rw [List.take_of_length_le hx, List.take_of_length_le hy] at h
  have hc := borrowDigits_carry xs ys n
  have hout := bitsToNat_lt_radix (borrowDigits xs ys n).1
  rw [borrowDigits_length] at hout
  split_ifs with hz
  · rw [hz, Nat.mul_zero, Nat.add_zero] at h
    omega
  · have he : (borrowDigits xs ys n).2 = 1 := by omega
    rw [he, Nat.mul_one] at h
    omega

theorem borrowDigits_result (xs ys : List Bool) (n : ℕ)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n) :
    (if (borrowDigits xs ys n).2 = 0 then normalizeDigits (borrowDigits xs ys n).1 else []) =
      Sim.truncatedSub xs ys := by
  have hv := borrowDigits_value xs ys n hx hy
  have hcanon : normalizeDigits (Sim.truncatedSub xs ys) = Sim.truncatedSub xs ys := by
    dsimp only [Sim.truncatedSub]
    split_ifs <;> simp [normalizeDigits_eq_bits, bitsToNat_bits, bitsToNat]
  rw [normalizeDigits_eq_bits, Sim.truncatedSub_value] at hcanon
  rw [← hcanon]
  split_ifs with hz
  · rw [ite_eq_left hz] at hv
    rw [normalizeDigits_eq_bits, hv]
  · rw [ite_eq_right hz] at hv
    rw [← hv]
    rfl

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
