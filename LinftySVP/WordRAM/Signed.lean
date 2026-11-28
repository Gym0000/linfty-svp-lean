import LinftySVP.WordRAM.Expression
import LinftySVP.Algorithm.Specification
import LinftySVP.Preprocessing.RoundingArithmetic
import FastersvpLean.GDD26.WordRAMLemmas

/-! # Signed arithmetic from verified natural multiword expressions

Integers are differences of two nonnegative multiword values. Every result is
normalized to positive/negative parts. The formulas use only the five verified
natural operations, so signs never require an unbounded physical word.
Euclidean division matches `Int.ediv`, including negative dividends and zero
divisors; this convention differs from truncation towards zero.
-/

namespace LinftySVP.WordRAM.Signed

open Multiword

structure Pair where
  positive : ℕ
  negative : ℕ
  deriving DecidableEq

@[ext] theorem Pair.ext {x y : Pair} (hp : x.positive = y.positive)
    (hn : x.negative = y.negative) : x = y := by
  cases x; cases y; congr

def Pair.value (x : Pair) : ℤ := (x.positive : ℤ) - x.negative
def Pair.encode (z : ℤ) : Pair := ⟨z.toNat, (-z).toNat⟩
def Pair.Canonical (x : Pair) : Prop := x.positive = 0 ∨ x.negative = 0

@[simp] theorem Pair.value_encode (z : ℤ) : (Pair.encode z).value = z := by
  dsimp [Pair.encode, Pair.value]
  omega

@[simp] theorem Pair.encode_nat (n : ℕ) : Pair.encode (n : ℤ) = ⟨n, 0⟩ := by
  apply Pair.ext <;> dsimp [Pair.encode] <;> omega

@[simp] theorem Pair.encode_ofNat (n : ℕ) : Pair.encode (Int.ofNat n) = ⟨n, 0⟩ := Pair.encode_nat n
@[simp] theorem Pair.encode_zero : Pair.encode 0 = ⟨0, 0⟩ := rfl

@[simp] theorem Pair.encode_negSucc (n : ℕ) : Pair.encode (Int.negSucc n) = ⟨0, n + 1⟩ := by
  apply Pair.ext <;> dsimp [Pair.encode] <;> omega

theorem Pair.canonical_encode (z : ℤ) : (Pair.encode z).Canonical := by
  dsimp [Pair.encode, Pair.Canonical]
  omega

def Pair.normalize (x : Pair) : Pair := ⟨x.positive - x.negative, x.negative - x.positive⟩

@[simp] theorem Pair.value_normalize (x : Pair) : x.normalize.value = x.value := by
  dsimp [Pair.normalize, Pair.value]
  omega

theorem Pair.normalize_canonical (x : Pair) : x.normalize.Canonical := by
  dsimp [Pair.normalize, Pair.Canonical]
  omega

def add (x y : Pair) : Pair :=
  (Pair.mk (x.positive + y.positive) (x.negative + y.negative)).normalize
def sub (x y : Pair) : Pair :=
  (Pair.mk (x.positive + y.negative) (x.negative + y.positive)).normalize
def mul (x y : Pair) : Pair :=
  (Pair.mk (x.positive * y.positive + x.negative * y.negative)
    (x.positive * y.negative + x.negative * y.positive)).normalize

@[simp] theorem add_value (x y : Pair) : (add x y).value = x.value + y.value := by
  rw [add, Pair.value_normalize]
  dsimp [Pair.value]
  push_cast
  ring
@[simp] theorem sub_value (x y : Pair) : (sub x y).value = x.value - y.value := by
  rw [sub, Pair.value_normalize]
  dsimp [Pair.value]
  push_cast
  ring
@[simp] theorem mul_value (x y : Pair) : (mul x y).value = x.value * y.value := by
  rw [mul, Pair.value_normalize]
  dsimp [Pair.value]
  push_cast
  ring

/-- Branch-free zero test, realized using natural division. -/
def nonzero (a : ℕ) : ℕ := 1 - 1 / (a + 1)

@[simp] theorem nonzero_zero : nonzero 0 = 0 := rfl
theorem nonzero_pos {a : ℕ} (ha : 0 < a) : nonzero a = 1 := by
  simp [nonzero, Nat.div_eq_of_lt (by omega : 1 < a + 1)]

def quotient (x y : Pair) : Pair :=
  let xp := x.positive - x.negative
  let xn := x.negative - x.positive
  let yp := y.positive - y.negative
  let yn := y.negative - y.positive
  let d := yp + yn
  let qp := xp / d
  let qn := (xn + (d - 1) * nonzero xn) / d
  ⟨qp * nonzero yp + qn * nonzero yn, qn * nonzero yp + qp * nonzero yn⟩

def remainder (x y : Pair) : Pair := sub x (mul (quotient x y) y)

theorem canonical_eq_encode {x : Pair} (h : x.Canonical) : Pair.encode x.value = x := by
  ext <;> dsimp [Pair.encode, Pair.value] <;> rcases h with h | h <;>
    simp only [h, Nat.cast_zero] <;> omega

private theorem ceil_div (a b : ℕ) :
    ((a + 1) + b) / (b + 1) = a / (b + 1) + 1 := by
  have he : (a + 1) + b = a + (b + 1) := by omega
  rw [he, Nat.add_div_right _ (by omega)]

theorem quotient_encode (x y : ℤ) :
    (quotient (Pair.encode x) (Pair.encode y)).value = x / y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      cases b with
      | zero => simp [Pair.encode_ofNat, Pair.encode_nat, quotient, Pair.value, nonzero]
      | succ b => simp only [Pair.encode_ofNat, quotient, Pair.value, Nat.sub_zero,
          Nat.zero_sub, Nat.zero_add, Nat.add_zero, nonzero_zero, Nat.zero_div,
          Nat.zero_mul, Nat.mul_zero, Nat.mul_one, nonzero_pos (Nat.succ_pos b)]
                  rfl
    | negSucc b =>
      simp only [Pair.encode_ofNat, Pair.encode_negSucc, quotient, Pair.value, Nat.sub_zero,
        Nat.zero_sub, Nat.zero_add, Nat.add_zero, nonzero_zero, Nat.zero_div,
        Nat.zero_mul, Nat.mul_zero, Nat.mul_one, nonzero_pos (Nat.succ_pos b)]
      simpa only [Int.natCast_zero, zero_sub] using (Int.ofNat_ediv_negSucc (a := a) (b := b)).symm
  | negSucc a =>
    cases y with
    | ofNat b =>
      cases b with
      | zero => simp [Pair.encode_ofNat, Pair.encode_nat, quotient, Pair.value, nonzero]
      | succ b =>
        simp only [Pair.encode_ofNat, Pair.encode_negSucc, quotient, Pair.value, Nat.sub_zero,
          Nat.zero_sub, Nat.zero_add, Nat.add_zero, nonzero_zero, Nat.zero_div,
          Nat.zero_mul, Nat.mul_zero, Nat.mul_one, nonzero_pos (Nat.succ_pos a),
          nonzero_pos (Nat.succ_pos b), Nat.add_sub_cancel, ceil_div]
        rfl
    | negSucc b =>
      simp only [Pair.encode_negSucc, quotient, Pair.value, Nat.sub_zero,
        Nat.zero_sub, Nat.zero_add, Nat.add_zero, nonzero_zero, Nat.zero_div,
        Nat.zero_mul, Nat.mul_zero, Nat.mul_one, nonzero_pos (Nat.succ_pos a),
        nonzero_pos (Nat.succ_pos b), Nat.add_sub_cancel, ceil_div]
      rfl

theorem quotient_value (x y : Pair) (hx : x.Canonical) (hy : y.Canonical) :
    (quotient x y).value = x.value / y.value := by
  rw [← canonical_eq_encode hx, ← canonical_eq_encode hy]
  simpa using quotient_encode x.value y.value

theorem remainder_value (x y : Pair) (hx : x.Canonical) (hy : y.Canonical) :
    (remainder x y).value = x.value % y.value := by
  rw [remainder, sub_value, mul_value, quotient_value x y hx hy]
  have h := Int.ediv_mul_add_emod x.value y.value
  omega

/-- A pair of natural expression bodies implements one signed value. -/
structure PairExpr where
  positive : Expr
  negative : Expr
  deriving DecidableEq

def PairExpr.eval (e : PairExpr) (env : ℕ → ℕ) : Pair := ⟨e.positive.eval env, e.negative.eval env⟩

def plus (a b : Expr) := Expr.binary .add a b
def minus (a b : Expr) := Expr.binary .sub a b
def times (a b : Expr) := Expr.binary .mul a b
def divide (a b : Expr) := Expr.binary .div a b
def nz (a : Expr) := minus (.literal 1) (divide (.literal 1) (plus a (.literal 1)))

def PairExpr.normalize (x : PairExpr) : PairExpr :=
  ⟨minus x.positive x.negative, minus x.negative x.positive⟩
def PairExpr.add (x y : PairExpr) : PairExpr :=
  (PairExpr.mk (plus x.positive y.positive) (plus x.negative y.negative)).normalize
def PairExpr.sub (x y : PairExpr) : PairExpr :=
  (PairExpr.mk (plus x.positive y.negative) (plus x.negative y.positive)).normalize
def PairExpr.mul (x y : PairExpr) : PairExpr :=
  (PairExpr.mk (plus (times x.positive y.positive) (times x.negative y.negative))
    (plus (times x.positive y.negative) (times x.negative y.positive))).normalize

def PairExpr.quotient (x y : PairExpr) : PairExpr :=
  let xp := minus x.positive x.negative
  let xn := minus x.negative x.positive
  let yp := minus y.positive y.negative
  let yn := minus y.negative y.positive
  let d := plus yp yn
  let qp := divide xp d
  let qn := divide (plus xn (times (minus d (.literal 1)) (nz xn))) d
  ⟨plus (times qp (nz yp)) (times qn (nz yn)),
    plus (times qn (nz yp)) (times qp (nz yn))⟩

def PairExpr.remainder (x y : PairExpr) : PairExpr := x.sub ((x.quotient y).mul y)

@[simp] theorem PairExpr.eval_normalize (x : PairExpr) (env : ℕ → ℕ) :
    x.normalize.eval env = (x.eval env).normalize := rfl
@[simp] theorem PairExpr.eval_add (x y : PairExpr) (env : ℕ → ℕ) :
    (x.add y).eval env = Signed.add (x.eval env) (y.eval env) := rfl
@[simp] theorem PairExpr.eval_sub (x y : PairExpr) (env : ℕ → ℕ) :
    (x.sub y).eval env = Signed.sub (x.eval env) (y.eval env) := rfl
@[simp] theorem PairExpr.eval_mul (x y : PairExpr) (env : ℕ → ℕ) :
    (x.mul y).eval env = Signed.mul (x.eval env) (y.eval env) := rfl
@[simp] theorem PairExpr.eval_quotient (x y : PairExpr) (env : ℕ → ℕ) :
    (x.quotient y).eval env = Signed.quotient (x.eval env) (y.eval env) := rfl
@[simp] theorem PairExpr.eval_remainder (x y : PairExpr) (env : ℕ → ℕ) :
    (x.remainder y).eval env = Signed.remainder (x.eval env) (y.eval env) := rfl

def left : PairExpr := ⟨.input 0, .input 1⟩
def right : PairExpr := ⟨.input 2, .input 3⟩

inductive Operation where
  | add | sub | mul | ediv | emod
  deriving DecidableEq

def Operation.expression : Operation → PairExpr
  | .add => left.add right
  | .sub => left.sub right
  | .mul => left.mul right
  | .ediv => (left.quotient right).normalize
  | .emod => left.remainder right

def Operation.eval : Operation → ℤ → ℤ → ℤ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .ediv => (· / ·)
  | .emod => (· % ·)

/-- The same proof covers signed division and remainder with zero/negative
divisors. All executable expressions use the actual natural multiword kernels. -/
theorem expression_value (op : Operation) (env : ℕ → ℕ)
    (hx : (left.eval env).Canonical) (hy : (right.eval env).Canonical) :
    (op.expression.eval env).value = op.eval (left.eval env).value (right.eval env).value := by
  cases op <;> simp only [Operation.expression, Operation.eval, PairExpr.eval_add,
    PairExpr.eval_sub, PairExpr.eval_mul, PairExpr.eval_quotient,
    PairExpr.eval_remainder, PairExpr.eval_normalize]
  · exact add_value _ _
  · exact sub_value _ _
  · exact mul_value _ _
  · exact (Pair.value_normalize _).trans (quotient_value _ _ hx hy)
  · exact remainder_value _ _ hx hy

theorem expression_canonical (op : Operation) (env : ℕ → ℕ) :
    (op.expression.eval env).Canonical := by
  cases op <;> simp only [Operation.expression, PairExpr.eval_add, PairExpr.eval_sub,
    PairExpr.eval_mul, PairExpr.eval_normalize, PairExpr.eval_remainder]
  all_goals exact Pair.normalize_canonical _

end LinftySVP.WordRAM.Signed
