import LinftySVP.Preprocessing.LLLGeometry
import LinftySVP.Preprocessing.Geometry
import LinftySVP.Literature.LLL
import LinftySVP.Preprocessing.MatrixEncoding
import FastersvpLean.GDD26.Problem
import FastersvpLean.GDD26.A4MathBounds
import FastersvpLean.GDD26.Hermite
import FastersvpLean.GDD26.A4MathCompletion
import FastersvpLean.GDD26.A4MathProjection
import LinftySVP.Preprocessing.SizeReduction

/-!
# Polynomial-size completion from the published L7 program certificate

An arbitrary unimodular completion need not have small coefficients. Here a
supported execution of the requested CompletionCertificate supplies a specific
completion, whose actual output length is bounded by that SAME program's peak
space. No implementation of that standard program or its caller is asserted.
-/

noncomputable section
namespace LinftySVP.Preprocessing

open FasterSVP.GDD26 FasterSVP.GDD26.A4Math

theorem matrix_entry_encoding_length_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (r : Fin m) (j : Fin d) : (encRat (A r j)).length ≤ size A := by
  have hrow := Finset.single_le_sum (f := fun c : Fin d => (encRat (A r c)).length)
    (fun c _ => Nat.zero_le _) (Finset.mem_univ j)
  have hsum := Finset.single_le_sum
    (f := fun a : Fin m => ∑ c : Fin d, (encRat (A a c)).length)
    (fun a _ => Nat.zero_le _) (Finset.mem_univ r)
  rw [Encoding.size_eq_sum]
  omega

end LinftySVP.Preprocessing
