import LinftySVP.WordRAM.Expression
import LinftySVP.Random.BoundedUniform

/-! # Source-only width inference for fixed arithmetic expressions

The inferred width is linear in operand width for each fixed source expression.
Its coefficient depends only on fixed program syntax, never on loop counts.
-/

namespace LinftySVP.WordRAM.Multiword

open FasterSVP.GDD26

private theorem bits_le_of_le {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h

private theorem operation_bits (op : Operation) (a b A B : ℕ)
    (ha : a.bits.length ≤ A) (hb : b.bits.length ≤ B) :
    (op.eval a b).bits.length ≤ A + B + 1 := by
  have ha' : Algorithm.bits (a : ℤ) ≤ A := by simpa [Algorithm.bits, FasterSVP.RAM.bits, Nat.size_eq_bits_len] using ha
  have hb' : Algorithm.bits (b : ℤ) ≤ B := by simpa [Algorithm.bits, FasterSVP.RAM.bits, Nat.size_eq_bits_len] using hb
  cases op with
  | add =>
    have h := Random.bits_add_le (a : ℤ) (b : ℤ) (L := A + B) (by omega) (by omega)
    simpa only [Operation.eval, ← Int.natCast_add, Algorithm.bits, FasterSVP.RAM.bits,
      Int.natAbs_natCast, Nat.size_eq_bits_len] using h
  | sub => exact (bits_le_of_le (Nat.sub_le a b)).trans (by omega)
  | mul =>
    have h := Random.bits_mul_le (a : ℤ) (b : ℤ)
    simp only [Algorithm.bits, FasterSVP.RAM.bits, Int.natAbs_mul, Int.natAbs_natCast,
      Nat.size_eq_bits_len] at h
    have haSize : Nat.size a ≤ A := by simpa only [Nat.size_eq_bits_len] using ha
    have hbSize : Nat.size b ≤ B := by simpa only [Nat.size_eq_bits_len] using hb
    simpa only [Operation.eval, Nat.size_eq_bits_len] using (by omega)
  | div => exact (bits_le_of_le (Nat.div_le_self a b)).trans (by omega)
  | mod => exact (bits_le_of_le (Nat.mod_le a b)).trans (by omega)

namespace Expr

def width (L : ℕ) : Expr → ℕ
  | .input _ => L
  | .literal n => n.bits.length
  | .binary _ a b => a.width L + b.width L + 1

def factor : Expr → ℕ
  | .input _ => 1
  | .literal n => n.bits.length + 1
  | .binary _ a b => a.factor + b.factor + 1

theorem Width.mono {e : Expr} {env : ℕ → ℕ} {A B : ℕ} (h : e.Width env A) (hab : A ≤ B) :
    e.Width env B := by
  induction e with
  | input i => exact h.trans hab
  | literal n => exact h.trans hab
  | binary op a b iha ihb => exact ⟨iha h.1, ihb h.2.1, h.2.2.trans hab⟩

theorem inferred_width (e : Expr) (env : ℕ → ℕ) (L : ℕ)
    (h : ∀ i, (env i).bits.length ≤ L) : e.Width env (e.width L) := by
  induction e with
  | input i => exact h i
  | literal n => exact le_rfl
  | binary op a b iha ihb =>
    exact ⟨iha.mono (by dsimp [width]; omega), ihb.mono (by dsimp [width]; omega),
      operation_bits op _ _ _ _ iha.result ihb.result⟩

theorem width_linear (e : Expr) (L : ℕ) : e.width L ≤ e.factor * (L + 1) := by
  induction e with
  | input i => dsimp [width, factor]; omega
  | literal n => dsimp [width, factor]; nlinarith
  | binary op a b iha ihb =>
    dsimp only [width, factor]
    nlinarith

theorem width_contract (e : Expr) (env : ℕ → ℕ) (L : ℕ)
    (h : ∀ i, (env i).bits.length ≤ L) : e.Width env (e.factor * (L + 1)) :=
  (e.inferred_width env L h).mono (e.width_linear L)

end Expr
end LinftySVP.WordRAM.Multiword
