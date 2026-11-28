import LinftySVP.Lattice.Basic
import LinftySVP.Geometry.Basic

/-!
# The box Fourier weight and the actual dual column lattice

The manuscript uses `sin (π t) / (π t)`, with value one at zero.  In particular
its sinc is not Mathlib's unnormalised `Real.sinc`.  Every lattice in this file
is a view of the public rational column lattice; no new lattice representation
is introduced.
-/

noncomputable section

namespace LinftySVP.Analysis

open scoped BigOperators

variable {n : ℕ}

/-- The normalised sinc convention of the manuscript, including its value at zero. -/
def normalizedSinc (t : ℝ) : ℝ := Real.sinc (Real.pi * t)

@[simp] theorem normalizedSinc_zero : normalizedSinc 0 = 1 := by
  simp [normalizedSinc]

/-- The product of squared normalised box Fourier factors. -/
def sincWeight (R : ℝ) (ξ : Fin n → ℝ) : ℝ :=
  ∏ i, normalizedSinc (R * ξ i) ^ 2

theorem sincWeight_nonneg (R : ℝ) (ξ : Fin n → ℝ) : 0 ≤ sincWeight R ξ :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

@[simp] theorem sincWeight_zero (R : ℝ) : sincWeight R (0 : Fin n → ℝ) = 1 := by
  simp [sincWeight]

/-- Inverse transpose, appropriate for the public **column** convention `B ℤⁿ`. -/
def dualBasis (B : RationalBasis n) : RationalBasis n := B⁻¹.transpose

theorem dualBasis_det_ne_zero {B : RationalBasis n} (hB : B.det ≠ 0) :
    (dualBasis B).det ≠ 0 := by
  simp [dualBasis, Matrix.det_nonsing_inv, hB]

theorem transpose_mul_dualBasis (B : RationalBasis n) (hB : B.det ≠ 0) :
    B.transpose * dualBasis B = 1 := by
  rw [dualBasis, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul B
    (isUnit_iff_ne_zero.mpr hB), Matrix.transpose_one]

theorem dual_pairing_latticeMap (B : RationalBasis n) (hB : B.det ≠ 0)
    (z w : Fin n → ℤ) :
    dotProduct (latticeMap (dualBasis B) z) (latticeMap B w) =
      ((∑ i, z i * w i : ℤ) : ℚ) := by
  have hz : B.transpose.mulVec (latticeMap (dualBasis B) z) = fun i => (z i : ℚ) := by
    rw [latticeMap_apply, Matrix.mulVec_mulVec, transpose_mul_dualBasis B hB,
      Matrix.one_mulVec]
  rw [latticeMap_apply B,
    ← Matrix.dotProduct_transpose_mulVec B (fun i => (w i : ℚ))
      (latticeMap (dualBasis B) z), hz]
  simp [dotProduct, mul_comm]

/-- Rational coordinates of a dual frequency, embedded using the public map. -/
def dualCoordinate (B : RationalBasis n) (z : Fin n → ℤ) : Fin n → ℝ :=
  realEmbedding (latticeMap (dualBasis B) z)

theorem dualCoordinate_eq (B : RationalBasis n) (z : Fin n → ℤ) :
    dualCoordinate B z = (realBasis (dualBasis B)).mulVec (fun i => (z i : ℝ)) :=
  realEmbedding_latticeMap _ _

/-- The zero frequency, with the existing lattice membership proof. -/
def zeroFrequency (B : RationalBasis n) : lattice (dualBasis B) :=
  ⟨0, zero_mem_lattice _⟩

/-- The actual dual weight, with only zero frequency removed. -/
def thetaTerm (B : RationalBasis n) (R : ℝ) (ξ : lattice (dualBasis B)) : ℝ :=
  if ξ.1 = 0 then 0 else sincWeight R (realEmbedding ξ.1)

theorem thetaTerm_nonneg (B : RationalBasis n) (R : ℝ) (ξ : lattice (dualBasis B)) :
    0 ≤ thetaTerm B R ξ := by
  unfold thetaTerm
  split_ifs <;> simp_all [sincWeight_nonneg]

/-- The manuscript's real Θ series. Convergence is supplied before using any identity. -/
def theta (B : RationalBasis n) (R : ℝ) : ℝ := ∑' ξ, thetaTerm B R ξ

/-- The nonnegative extended-real Θ series, suitable for random-kernel mass averages. -/
def thetaENNReal (B : RationalBasis n) (R : ℝ) : ENNReal :=
  ∑' ξ, ENNReal.ofReal (thetaTerm B R ξ)

theorem theta_nonneg (B : RationalBasis n) (R : ℝ) : 0 ≤ theta B R :=
  tsum_nonneg (thetaTerm_nonneg B R)

/-- Primal box autocorrelation mass, with the full side-length convention for `R`. -/
def latticeTentMass (B : RationalBasis n) (R : ℝ) : ℝ :=
  ∑' w : lattice B, ∏ i, Geometry.tent R (realEmbedding w.1 i)

/-- The public embedding identifies rational lattice members with the real lattice view. -/
def latticeRealEquiv (B : RationalBasis n) : lattice B ≃ realLattice B :=
  Equiv.ofBijective (fun w => ⟨realEmbedding w.1,
    (realEmbedding_mem_realLattice_iff B w.1).mpr w.2⟩) (by
      constructor
      · intro v w h
        apply Subtype.ext
        exact realEmbedding_injective (congrArg Subtype.val h)
      · intro x
        obtain ⟨v, hv, h⟩ := (mem_realLattice_iff B x.1).mp x.2
        exact ⟨⟨v, hv⟩, Subtype.ext h⟩)

@[simp] theorem latticeRealEquiv_apply (B : RationalBasis n) (w : lattice B) :
    (latticeRealEquiv B w).1 = realEmbedding w.1 := rfl

/-- The primal mass is the same sum used by the real-coordinate packing theorems. -/
theorem latticeTentMass_eq_real (B : RationalBasis n) (R : ℝ) :
    latticeTentMass B R = ∑' w : realLattice B, ∏ i, Geometry.tent R (w.1 i) :=
  (latticeRealEquiv B).tsum_eq (fun w => ∏ i, Geometry.tent R (w.1 i))

end LinftySVP.Analysis
