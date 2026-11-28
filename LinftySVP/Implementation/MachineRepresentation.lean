import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Algorithm.Structured
import LinftySVP.Preprocessing.RoundingArithmetic
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Algorithm.Procedure
import LinftySVP.Moments.Occurrence

/-!
# Flat occurrence vectors and charged array loading

The assertions here describe real, caller supplied capacities. Occurrence IDs
are positions, and coordinates use row major order. No distinctness, nonzero,
or sign condition is imposed on vector values. Rational coordinates retain
their exact reduced numerator and positive denominator in separate planes.

`loadProc` runs a fixed four instruction ABI setup followed by the control-14
runtime copy. Its count and pointers are read from cells 6, 7 and 8; neither
the source text nor its loop is generated from the array length. The codec
and the representation predicates are specifications, not free loading code.
-/

noncomputable section

namespace LinftySVP.Implementation.MachineRepresentation

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured

/-- Row major position, valid also when a capacity or dimension is zero. -/
def position {count dim : ℕ} (i : Fin count) (j : Fin dim) : Fin (count * dim) :=
  finProdFinEquiv (i, j)

@[simp] theorem position_val {count dim : ℕ} (i : Fin count) (j : Fin dim) :
    (position i j).val = j.val + dim * i.val := rfl

/-- Flattening is proof metadata. Physical copying is supplied by `loadProc`. -/
def flatten {α : Type*} {count dim : ℕ} (v : Fin count → Fin dim → α)
    (k : Fin (count * dim)) : α :=
  v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

@[simp] theorem flatten_position {α : Type*} {count dim : ℕ}
    (v : Fin count → Fin dim → α) (i : Fin count) (j : Fin dim) :
    flatten v (position i j) = v i j := by
  simp [flatten, position]

/-! ## A fixed, charged ABI setup and runtime copy -/

namespace CopyLoad

open LinftySVP.Implementation

end CopyLoad

end LinftySVP.Implementation.MachineRepresentation
