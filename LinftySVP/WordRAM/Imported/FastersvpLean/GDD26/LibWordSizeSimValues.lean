import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticDivision

/-!
# Binary values for an exact-width interpreter

Virtual values are little-endian digit lists. In particular, neither a virtual
word nor the virtual modulus is assumed to fit in a physical word. Low words
are computed by taking digits and high words by dropping digits. Subtraction
retains the RAM's truncated-natural convention, and division retains its
zero-divisor convention.

These are representation lemmas, rather than a certificate for a RAM program.
The executable arithmetic blocks remain those of `LibArithmetic*`.
-/

namespace FasterSVP.GDD26.WordRAM.LibWordSize.Sim

open FasterSVP.GDD26 FasterSVP.GDD26.Lib.Binary

/-- Appendix C.1.1: "Multiword arithmetic is charged."
Splitting a binary digit list at any position gives its radix decomposition. -/
theorem split_value (xs : List Bool) (w : ℕ) :
    bitsToNat xs = bitsToNat (xs.take w) + 2 ^ w * bitsToNat (xs.drop w) := by
  induction w generalizing xs with
  | zero => simp [bitsToNat]
  | succ w ih =>
      cases xs with
      | nil => simp [bitsToNat]
      | cons b xs =>
          simp only [List.take_succ_cons, List.drop_succ_cons, bitsToNat, Nat.pow_succ]
          rw [ih xs]
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Appendix C.1.1: "Multiword arithmetic is charged."
Discarding the low `w` digits implements the exact virtual high word. -/
theorem drop_value (xs : List Bool) (w : ℕ) :
    bitsToNat (xs.drop w) = bitsToNat xs / 2 ^ w := by
  have h := split_value xs w
  have hl := bitsToNat_lt_radix (xs.take w)
  have hw : 2 ^ (xs.take w).length ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) (List.length_take_le ..)
  rw [h, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (hl.trans_le hw), Nat.zero_add]

/-- Binary truncated subtraction, including underflow. -/
def truncatedSub (xs ys : List Bool) : List Bool :=
  let r := subDigits xs ys false
  if r.2 then [] else normalizeDigits r.1

/-- Appendix C.1.1: "Multiword arithmetic is charged."
The borrow flag implements natural subtraction without wraparound. -/
theorem truncatedSub_value (xs ys : List Bool) :
    bitsToNat (truncatedSub xs ys) = bitsToNat xs - bitsToNat ys := by
  by_cases h : bitsToNat xs < bitsToNat ys
  · have hb := (subDigits_borrow xs ys).2 h
    simp [truncatedSub, hb, bitsToNat, Nat.sub_eq_zero_of_le h.le]
  · obtain ⟨hb, hv⟩ := subDigits_of_le xs ys (by omega)
    simpa [truncatedSub, hb, normalizeDigits_value] using hv

/-- An arithmetic instruction's two virtual operands are digit lists. -/
inductive Arithmetic where
  | add | addCarry | sub | mul | mulHigh | div | mod | lt
  deriving DecidableEq

/-- Digit algorithms for the width-sensitive operations and natural arithmetic. -/
def Arithmetic.eval (op : Arithmetic) (w : ℕ) (xs ys : List Bool) : List Bool :=
  match op with
  | .add => normalizeDigits ((addDigits xs ys false).take w)
  | .addCarry => normalizeDigits ((addDigits xs ys false).drop w)
  | .sub => truncatedSub xs ys
  | .mul => normalizeDigits ((mulDigits xs ys).take w)
  | .mulHigh => normalizeDigits ((mulDigits xs ys).drop w)
  | .div => (divModDigits xs ys).1
  | .mod => (divModDigits xs ys).2
  | .lt => if (subDigits xs ys false).2 then [true] else []

end FasterSVP.GDD26.WordRAM.LibWordSize.Sim
