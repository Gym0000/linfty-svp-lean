import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticGCD
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticNat

/-!
# Multiword subtraction and restoring division

## Modelling notes

The operands are little-endian Boolean digit lists, exactly as in `encNat`.
The algorithms below use Boolean full subtractors and one restoring subtraction
per dividend digit. No operand is decoded into a RAM word. Their specifications
use `bitsToNat` to express values; that function is not called by the algorithms.
The proofs identify the quotient and remainder returned by `divModDigits` and
bound their digit lengths.

Appendix C.1.1 contains no numbered binary-arithmetic lemma. The docstrings quote
the computational model without assigning new lemma numbers to the paper.
-/

noncomputable section

namespace FasterSVP.GDD26.Lib.Binary

/-- Low digit of a full subtractor. -/
def differenceDigit (a b borrow : Bool) : Bool := xor (xor a b) borrow

/-- Outgoing borrow of a full subtractor. -/
def borrowDigit (a b borrow : Bool) : Bool :=
  ((!a) && b) || ((!a) && borrow) || (b && borrow)

/-- Appendix C.1.1: "Multiword arithmetic is charged."
The full subtractor retains the exact difference and the outgoing borrow. -/
theorem fullSubtractor_value (a b c : Bool) :
    digit (differenceDigit a b c) + digit b + digit c =
      digit a + 2 * digit (borrowDigit a b c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Subtract with zero padding to the longer operand and an incoming borrow.
The final Boolean records underflow; the low digits are retained on underflow. -/
def subDigits : List Bool → List Bool → Bool → List Bool × Bool
  | [], [], c => ([], c)
  | a :: as, [], c =>
      let r := subDigits as [] (borrowDigit a false c)
      (differenceDigit a false c :: r.1, r.2)
  | [], b :: bs, c =>
      let r := subDigits [] bs (borrowDigit false b c)
      (differenceDigit false b c :: r.1, r.2)
  | a :: as, b :: bs, c =>
      let r := subDigits as bs (borrowDigit a b c)
      (differenceDigit a b c :: r.1, r.2)

/-- Appendix C.1.1: "Multiword arithmetic is charged."
Subtraction visits precisely the longer operand's number of digits. -/
theorem subDigits_length (as bs : List Bool) (c : Bool) :
    (subDigits as bs c).1.length = max as.length bs.length := by
  induction as generalizing bs c with
  | nil =>
      induction bs generalizing c with
      | nil => simp [subDigits]
      | cons b bs ih => simp [subDigits, ih]
  | cons a as ih =>
      cases bs with
      | nil => simp [subDigits, ih]
      | cons b bs => simp [subDigits, ih, Nat.add_max_add_right]

/-- Appendix C.1.1: "Multiword arithmetic is charged."
A digit list, including any high zero digits, fits below its positional radix. -/
theorem bitsToNat_lt_radix (as : List Bool) : bitsToNat as < 2 ^ as.length := by
  induction as with
  | nil => simp [bitsToNat]
  | cons a as ih =>
      cases a <;>
        simp only [bitsToNat, List.length_cons, Nat.pow_succ,
          Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Appendix C.1.1: "Multiword arithmetic is charged."
Multiword subtraction satisfies the radix/borrow identity without assuming that
either operand fits in one machine word. -/
theorem subDigits_value (as bs : List Bool) (c : Bool) :
    bitsToNat (subDigits as bs c).1 + bitsToNat bs + digit c =
      bitsToNat as + 2 ^ max as.length bs.length * digit (subDigits as bs c).2 := by
  induction as generalizing bs c with
  | nil =>
      induction bs generalizing c with
      | nil => simp [subDigits, bitsToNat]
      | cons b bs ih =>
          have hi := ih (borrowDigit false b c)
          have hf := fullSubtractor_value false b c
          simp only [subDigits, List.length_cons, List.length_nil, zero_max,
            bitsToNat, Nat.pow_succ] at hi ⊢
          change digit (differenceDigit false b c) +
            2 * bitsToNat (subDigits [] bs (borrowDigit false b c)).1 +
            (digit b + 2 * bitsToNat bs) + digit c =
              0 + 2 ^ bs.length * 2 * digit (subDigits [] bs (borrowDigit false b c)).2
          simp only [show digit false = 0 from rfl, Nat.zero_add] at hf
          nlinarith
  | cons a as ih =>
      cases bs with
      | nil =>
          have hi := ih [] (borrowDigit a false c)
          have hf := fullSubtractor_value a false c
          simp only [subDigits, List.length_cons, List.length_nil, max_zero,
            bitsToNat, Nat.pow_succ] at hi ⊢
          change digit (differenceDigit a false c) +
            2 * bitsToNat (subDigits as [] (borrowDigit a false c)).1 + 0 + digit c =
              digit a + 2 * bitsToNat as +
                2 ^ as.length * 2 * digit (subDigits as [] (borrowDigit a false c)).2
          simp only [show digit false = 0 from rfl, Nat.add_zero] at hf
          nlinarith
      | cons b bs =>
          have hi := ih bs (borrowDigit a b c)
          have hf := fullSubtractor_value a b c
          simp only [subDigits, List.length_cons, Nat.add_max_add_right,
            bitsToNat, Nat.pow_succ] at hi ⊢
          change digit (differenceDigit a b c) +
            2 * bitsToNat (subDigits as bs (borrowDigit a b c)).1 +
            (digit b + 2 * bitsToNat bs) + digit c =
              digit a + 2 * bitsToNat as +
                2 ^ max as.length bs.length * 2 * digit (subDigits as bs (borrowDigit a b c)).2
          nlinarith

/-- Appendix C.1.1: "Multiword arithmetic is charged."
The final borrow is exactly the unsigned comparison of the two operands. -/
theorem subDigits_borrow (as bs : List Bool) :
    (subDigits as bs false).2 = true ↔ bitsToNat as < bitsToNat bs := by
  have hv := subDigits_value as bs false
  have hr := bitsToNat_lt_radix (subDigits as bs false).1
  rw [subDigits_length] at hr
  cases hc : (subDigits as bs false).2 <;> simp [hc, digit] at hv ⊢ <;> omega

/-- Appendix C.1.1: "Multiword arithmetic is charged."
When subtraction does not underflow its retained digits are the exact difference. -/
theorem subDigits_of_le (as bs : List Bool) (h : bitsToNat bs ≤ bitsToNat as) :
    (subDigits as bs false).2 = false ∧
      bitsToNat (subDigits as bs false).1 = bitsToNat as - bitsToNat bs := by
  have hb : (subDigits as bs false).2 = false := by
    cases hc : (subDigits as bs false).2
    · rfl
    · have := (subDigits_borrow as bs).mp hc
      omega
  have hv := subDigits_value as bs false
  simp only [hb, digit, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hv
  exact ⟨hb, by omega⟩

/-- Remove high zero digits, retaining the little-endian representation. -/
def normalizeDigits : List Bool → List Bool
  | [] => []
  | b :: bs =>
      match normalizeDigits bs with
      | [] => if b then [true] else []
      | c :: cs => b :: c :: cs

/-- Appendix C.1.1: "Multiword arithmetic is charged."
Removing high zero digits preserves the represented natural number. -/
theorem normalizeDigits_value (as : List Bool) :
    bitsToNat (normalizeDigits as) = bitsToNat as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      cases hs : normalizeDigits as with
      | nil =>
          have hz : bitsToNat as = 0 := by simpa [hs, bitsToNat] using ih.symm
          cases a <;> simp [normalizeDigits, hs, bitsToNat, hz]
      | cons b bs => simp_all [normalizeDigits, bitsToNat]

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices,
code descriptions, output, and temporary storage."
Normalization never allocates more output digits than were supplied. -/
theorem normalizeDigits_length (as : List Bool) :
    (normalizeDigits as).length ≤ as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      cases hs : normalizeDigits as with
      | nil => cases a <;> simp [normalizeDigits, hs]
      | cons b bs => simp_all [normalizeDigits]

/-- Appendix C.1.1: "Lattice coordinates, quotient labels, membership, and squared
norms are exact rational data."
Removing high zero digits produces precisely the canonical digits used by `encNat`. -/
theorem normalizeDigits_eq_bits (as : List Bool) :
    normalizeDigits as = (bitsToNat as).bits := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      by_cases hz : bitsToNat as = 0
      · have hn : normalizeDigits as = [] := by simp [ih, hz]
        cases a <;> simp [normalizeDigits, hn, bitsToNat, hz]
      · have hn : normalizeDigits as ≠ [] := by
          intro he
          have hv := congrArg bitsToNat he
          rw [normalizeDigits_value] at hv
          exact hz hv
        have hb : (bitsToNat (a :: as)).bits = a :: (bitsToNat as).bits := by
          cases a with
          | false => simpa [bitsToNat] using Nat.bit0_bits (bitsToNat as) hz
          | true => simpa [bitsToNat, Nat.add_comm] using Nat.bit1_bits (bitsToNat as)
        rw [hb]
        cases hs : normalizeDigits as with
        | nil => exact (hn hs).elim
        | cons b bs => simpa [normalizeDigits, hs] using congrArg (List.cons a) ih

/-- Appendix C.1.1: "Multiword arithmetic is charged."
The value's binary length is at most the supplied digit-list length. -/
theorem bitsToNat_size_le (as : List Bool) : (bitsToNat as).size ≤ as.length :=
  Nat.size_le.mpr (bitsToNat_lt_radix as)

/-- Appendix C.1.1: "Multiword arithmetic is charged."
Testing for a nonzero natural requires only a Boolean scan of its digits. -/
theorem any_digit_iff (as : List Bool) : as.any id = true ↔ 0 < bitsToNat as := by
  induction as with
  | nil => simp [bitsToNat]
  | cons a as ih =>
      cases a <;> simp_all [bitsToNat]

/-- Restoring division, scanning the dividend from its highest digit down.
The quotient and remainder need not have their high zero digits removed.
Correctness of this loop assumes a positive divisor. -/
def divDigits : List Bool → List Bool → List Bool × List Bool
  | [], _ => ([], [])
  | a :: as, bs =>
      let qr := divDigits as bs
      let trial := a :: qr.2
      let diff := subDigits trial bs false
      if diff.2 then (false :: qr.1, trial) else (true :: qr.1, diff.1)

/-- Appendix C.1.1: "Lattice coordinates, quotient labels, membership, and squared
norms are exact rational data."
One restoring subtraction per input digit computes the exact quotient/remainder
identity with the remainder strictly below the positive divisor. -/
theorem divDigits_value (as bs : List Bool) (hb : 0 < bitsToNat bs) :
    bitsToNat as = bitsToNat bs * bitsToNat (divDigits as bs).1 +
      bitsToNat (divDigits as bs).2 ∧
      bitsToNat (divDigits as bs).2 < bitsToNat bs := by
  induction as with
  | nil => simp [divDigits, bitsToNat, hb]
  | cons a as ih =>
      have ha : digit a ≤ 1 := by cases a <;> decide
      have htrial : bitsToNat (a :: (divDigits as bs).2) =
          digit a + 2 * bitsToNat (divDigits as bs).2 := rfl
      by_cases hborrow : (subDigits (a :: (divDigits as bs).2) bs false).2 = true
      · have hlt := (subDigits_borrow _ _).mp hborrow
        simp only [divDigits, hborrow, ↓reduceIte, bitsToNat, Bool.false_eq_true,
          Nat.zero_add]
        change digit a + 2 * bitsToNat as =
          bitsToNat bs * (2 * bitsToNat (divDigits as bs).1) +
            (digit a + 2 * bitsToNat (divDigits as bs).2) ∧ _
        constructor
        · nlinarith [ih.1]
        · simpa only [bitsToNat] using hlt
      · have hle : bitsToNat bs ≤ bitsToNat (a :: (divDigits as bs).2) := by
          by_contra h
          exact hborrow ((subDigits_borrow _ _).mpr (by omega))
        have hfalse : (subDigits (a :: (divDigits as bs).2) bs false).2 = false :=
          (subDigits_of_le _ _ hle).1
        simp only [divDigits, hfalse, Bool.false_eq_true, ↓reduceIte, bitsToNat]
        change digit a + 2 * bitsToNat as =
          bitsToNat bs * (1 + 2 * bitsToNat (divDigits as bs).1) +
            bitsToNat (subDigits (a :: (divDigits as bs).2) bs false).1 ∧ _
        rw [(subDigits_of_le _ _ hle).2, htrial]
        rw [htrial] at hle
        constructor <;> nlinarith [ih.1, ih.2, Nat.sub_add_cancel hle]

/-- Appendix C.1.1: "Lattice coordinates, quotient labels, membership, and squared
norms are exact rational data."
The restoring loop agrees with exact natural quotient and remainder. -/
theorem divDigits_eq_div_mod (as bs : List Bool) (hb : 0 < bitsToNat bs) :
    bitsToNat (divDigits as bs).1 = bitsToNat as / bitsToNat bs ∧
      bitsToNat (divDigits as bs).2 = bitsToNat as % bitsToNat bs := by
  obtain ⟨heq, hr⟩ := divDigits_value as bs hb
  constructor
  · rw [heq, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Canonical quotient and remainder, including the RAM's natural-number
convention for a zero divisor. Only digits and Boolean tests are computed. -/
def divModDigits (as bs : List Bool) : List Bool × List Bool :=
  if bs.any id then
    let qr := divDigits as bs
    (normalizeDigits qr.1, normalizeDigits qr.2)
  else ([], normalizeDigits as)

/-- Appendix C.1.1: "Lattice coordinates, quotient labels, membership, and squared
norms are exact rational data."
Both outputs of division use exactly the canonical `encNat` digits. -/
theorem divModDigits_canonical (as bs : List Bool) :
    (divModDigits as bs).1 = (bitsToNat as / bitsToNat bs).bits ∧
      (divModDigits as bs).2 = (bitsToNat as % bitsToNat bs).bits := by
  by_cases hb : bs.any id = true
  · have hv := divDigits_eq_div_mod as bs ((any_digit_iff bs).mp hb)
    simp [divModDigits, hb, normalizeDigits_eq_bits, hv]
  · have hz : bitsToNat bs = 0 := by
      have := mt (any_digit_iff bs).mpr hb
      omega
    simp [divModDigits, hb, hz, normalizeDigits_eq_bits]

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices,
code descriptions, output, and temporary storage."
The canonical quotient never has more digits than the dividend. -/
theorem divModDigits_quotient_length (as bs : List Bool) :
    (divModDigits as bs).1.length ≤ as.length := by
  rw [(divModDigits_canonical as bs).1, Nat.size_eq_bits_len]
  exact (Nat.size_le_size (Nat.div_le_self _ _)).trans (bitsToNat_size_le as)

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices,
code descriptions, output, and temporary storage."
The canonical remainder never has more digits than the dividend. -/
theorem divModDigits_remainder_length (as bs : List Bool) :
    (divModDigits as bs).2.length ≤ as.length := by
  rw [(divModDigits_canonical as bs).2, Nat.size_eq_bits_len]
  exact (Nat.size_le_size (Nat.mod_le _ _)).trans (bitsToNat_size_le as)

end FasterSVP.GDD26.Lib.Binary
