import LinftySVP.Layered.Impl.Grid.Integer
import LinftySVP.Layered.Impl.Prime.Parameters

/-! Clearing a rational basis and an integer right inverse gives the two
integer matrices used by the period scan and coset reduction. Squaring
the signed inverse denominator makes Euclidean division valid for both
orientations of the basis. -/

namespace LinftySVP.Layered.Main.Impl.Grid
open Algorithm Model
open Prime.Prepare (integers denominator denominator_pos integer_matrix)
open scoped Matrix

def castMatrix {n} (C : ZMat n) : RationalBasis n := (Int.castRingHom ℚ).mapMatrix C

private theorem map_product {n} (C H : ZMat n) (s : ℤ)
    (law : C*H = s • (1 : ZMat n)) : castMatrix C * castMatrix H = (s : ℚ) • 1 := by
  change C.map (Int.castRingHom ℚ) * H.map (Int.castRingHom ℚ) = _
  rw [← Matrix.map_mul, law]
  ext i j
  change ((s * (1 : ZMat n) i j : ℤ) : ℚ) = (s : ℚ) * (1 : RationalBasis n) i j
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

theorem cleared_det {n} {A : RationalBasis n} (nz : A.det ≠ 0) : (integers A).det ≠ 0 := by
  intro h
  have eqn := congrArg Matrix.det (integer_matrix A)
  rw [← RingHom.map_det, Matrix.det_smul, h, map_zero] at eqn
  have pos : (0 : ℚ) < denominator A := by exact_mod_cast denominator_pos A
  exact (mul_ne_zero (pow_ne_zero _ pos.ne') nz) eqn.symm

theorem inverse_scaled {n} (A : RationalBasis n) (nz : A.det ≠ 0) (H : ZMat n) (s : ℤ)
    (law : integers A * H = s • (1 : ZMat n)) (i j : Fin n) :
    (denominator A : ℚ) * (H i j : ℚ) = (s : ℚ) * rationalInverse A i j := by
  have h := map_product _ _ _ law
  rw [show castMatrix (integers A) = (denominator A : ℚ) • A from integer_matrix A,
    Matrix.smul_mul] at h
  have eq := congrArg (fun M : RationalBasis n => A⁻¹ * M) h
  simp only [Matrix.mul_smul, Matrix.nonsing_inv_mul_cancel_left A _ (isUnit_iff_ne_zero.mpr nz),
    mul_one] at eq
  exact (rationalInverse_eq A).symm ▸ congrArg (fun M : RationalBasis n => M i j) eq

def numeratorFactor {n} (d : GridData n) (s : ℤ) : ℤ := s * d.delta.num * denominator d.gamma.basis
def positiveDivisor {n} (d : GridData n) (s : ℤ) : ℕ := s.natAbs^2 * d.delta.den

def formOfProduct {n} (d : GridData n) (nz : d.gamma.basis.det ≠ 0) (H : ZMat n) (s : ℤ)
    (signed : s ≠ 0) (law : integers d.gamma.basis * H = s • (1 : ZMat n)) : IntegerForm d where
  basis := integers d.gamma.basis
  scale := denominator d.gamma.basis
  scale_pos := denominator_pos _
  basis_entry i j := congrArg (fun M : RationalBasis n => M i j) (integer_matrix _)
  coeff := fun i j => numeratorFactor d s * H i j
  divisor := positiveDivisor d s
  divisor_pos := Nat.mul_pos (pow_pos (Int.natAbs_pos.mpr signed) _) d.delta.den_pos
  inv_entry i j := by
    have h := inverse_scaled d.gamma.basis nz H s law i j
    have hn : (s : ℚ) ≠ 0 := by exact_mod_cast signed
    have hd : (d.delta.den : ℚ) ≠ 0 := by exact_mod_cast d.delta.den_ne_zero
    simp only [numeratorFactor,positiveDivisor,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_natAbs,Int.cast_abs,sq_abs,← Rat.mul_den_eq_num]
    field_simp
    linear_combination d.delta * h

end LinftySVP.Layered.Main.Impl.Grid
