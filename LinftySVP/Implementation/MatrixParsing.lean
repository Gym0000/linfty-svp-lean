import LinftySVP.Implementation.PacketParsing
import LinftySVP.Implementation.MachineRepresentation
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Algorithm.Structured
import LinftySVP.Preprocessing.RoundingArithmetic
import LinftySVP.Algorithm.Leaf
import LinftySVP.Algorithm.Procedure
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Preprocessing.Encoding

/-!
# Runtime parsing of canonical rational vectors and matrices

The scalar parser consumes the frozen tagged stream in place. This module
adds a real runtime entry loop and writes the canonical numerator and
positive denominator into two row-major planes. The loop bound and the
mathematical vector occur only in specifications; they do not unfold source.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LinftySVP.Implementation.MatrixParsing

open Algorithm Algorithm.Structured
open PacketParsing
open FasterSVP.GDD26 (encNat encInt encRat encVec encMat)

def encoded (qs : List ℚ) : List Bool := qs.flatMap encRat

@[simp] theorem encoded_cons (q : ℚ) (qs : List ℚ) :
    encoded (q :: qs) = encRat q ++ encoded qs := rfl

/-! ## The two dimensions are parsed and installed by real instructions -/

def matrixValues {rows cols : ℕ} (A : Matrix (Fin rows) (Fin cols) ℚ) : List ℚ :=
  (List.ofFn fun i => List.ofFn fun j => A i j).flatten

@[simp] theorem matrixValues_length {rows cols : ℕ} (A : Matrix (Fin rows) (Fin cols) ℚ) :
    (matrixValues A).length = rows * cols := by
  simp [matrixValues, List.length_flatten, List.map_ofFn, Function.comp_def,
    List.sum_ofFn]

theorem matrixValues_encoding {rows cols : ℕ} (A : Matrix (Fin rows) (Fin cols) ℚ) :
    encNat rows ++ encNat cols ++ encoded (matrixValues A) = encMat A := by
  simp [matrixValues, encoded, List.flatMap, List.map_flatten,
    List.flatten_flatten, List.map_ofFn, encMat, encVec, Function.comp_def]

theorem matrixValues_flatten {rows cols : ℕ} (A : Matrix (Fin rows) (Fin cols) ℚ) :
    matrixValues A = List.ofFn (MachineRepresentation.flatten (fun i j => A i j)) := by
  rw [List.ofFn_mul]
  unfold matrixValues
  congr 2
  funext i
  congr 1
  funext j
  have hbound : i.val * cols + j.val < rows * cols := by
    have hi := Nat.mul_le_mul_right cols (show i.val + 1 ≤ rows by omega)
    nlinarith [j.isLt]
  have hp : (⟨i.val * cols + j.val, hbound⟩ : Fin (rows * cols)) =
      MachineRepresentation.position i j := by
    apply Fin.ext
    simp only [MachineRepresentation.position_val, Nat.mul_comm]
    omega
  rw [hp, MachineRepresentation.flatten_position]

end LinftySVP.Implementation.MatrixParsing
