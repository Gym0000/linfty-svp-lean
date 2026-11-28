import LinftySVP.Grid.FundamentalCell
import LinftySVP.Superlattice.Labels
import LinftySVP.Superlattice.StartingWidth
import LinftySVP.Random.BoundedUniform
import LinftySVP.Implementation.QuotientSampling

/-!
# Exact finite rational arithmetic

The inverse formula and scalar labels are T16's existing computable definitions.
The operations in this file are finite rational computations, with bridges to
the fixed column lattice, T05's floor rounding and the real infinity norm.
They are specifications for the corresponding RAM routines, not free RAM
instructions or certificates that those routines have already been compiled.
-/

namespace LinftySVP.Implementation

variable {n : ℕ}

/-- Exact coordinates, using the published adjugate/determinant inverse. -/
def rationalCoordinates (B : RationalBasis n) (x : Fin n → ℚ) : Fin n → ℚ :=
  (Superlattice.labelInverse B).mulVec x

theorem rationalCoordinates_latticeMap (B : RationalBasis n) (hB : B.det ≠ 0)
    (z : Fin n → ℤ) :
    rationalCoordinates B (latticeMap B z) = fun i => (z i : ℚ) := by
  rw [rationalCoordinates, Superlattice.labelInverse_eq, latticeMap_apply,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
    Matrix.one_mulVec]

/-- Rational view of T09's published exact maximum; zero in dimension zero. -/
def rationalInfNorm (x : Fin n → ℚ) : ℚ :=
  (Superlattice.exactInfNorm x : ℚ)

theorem rationalInfNorm_cast (x : Fin n → ℚ) :
    (rationalInfNorm x : ℝ) = infNorm x := by
  exact Superlattice.exactInfNorm_eq x

/-! ## A real RAM block for rational comparison

Cells 0/1 and 2/3 contain numerator/positive-denominator pairs. Cells 4, 5,
and 6 are explicitly reserved scratch cells. The final signed difference is
positive exactly when the first rational is smaller. The caller must pay for
packing these pairs and for its subsequent conditional jump.
-/

open Algorithm

end LinftySVP.Implementation
