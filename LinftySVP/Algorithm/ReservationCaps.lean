import LinftySVP.Algorithm.Trial
import LinftySVP.Moments.Tree
import LinftySVP.Moments.Target
import LinftySVP.Algorithm.Parameters

/-!
# W04.c: reservation counters and the original work cap

The observable in these bounds is the sum of the reservations made in one
untruncated reference execution.  The mean premise is an ordinary theorem
argument, so a consumer must prove it for its actual reference law.  Neither
actual execution time nor a time-coverage inequality appears in the argument.
-/

noncomputable section

namespace LinftySVP.Algorithm.ReservationCaps

open Moments Moments.Target
open scoped BigOperators Classical

/-- The original single-scale work cap.  The caller supplies the actual
positive polynomial price factor `p`, with no additional exponential factor. -/
def Wmax (n p : ℕ) : ℕ := 3 ^ n * 2 ^ (8 * h n) * p

/-- The reservation mean of one actual search, before the finite-family
union.  This factor does not include `Q` a second time. -/
def perSearchMeanEnvelope (C : ℝ) (n p : ℕ) : ℝ :=
  C * (p : ℝ) * 3 ^ n * 2 ^ (6 * h n)

theorem perSearchMeanEnvelope_div_Wmax (C : ℝ) (n p : ℕ) (hp : 0 < p) :
    perSearchMeanEnvelope C n p / (Wmax n p : ℝ) =
      C / (2 : ℝ) ^ (2 * h n) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  have h6 : (2 : ℝ) ^ (6 * h n) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (2 * h n) ≠ 0 := by positivity
  have he : (2 : ℝ) ^ (8 * h n) =
      2 ^ (6 * h n) * 2 ^ (2 * h n) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [perSearchMeanEnvelope, Wmax, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [he]
  field_simp [hpR, h3, h6, h2]

end LinftySVP.Algorithm.ReservationCaps
