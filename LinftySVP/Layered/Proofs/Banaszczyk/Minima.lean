import LinftySVP.Layered.Proofs.Banaszczyk.Gaussian
import FastersvpLean.GDD26.A4MathShortest

/-!
# Rational witnesses for the first and last Euclidean minima

For the endpoint of Banaszczyk (1993), (2.1), it suffices to hit the half
of each basis column within distance `R`. Doubling the resulting vectors
gives representatives of the standard basis modulo two, hence rationally
independent lattice vectors of length at most `2R`.
-/

noncomputable section

namespace LinftySVP.Layered.Proofs.Banaszczyk

open FasterSVP.GDD26 (lambdaN lambda1 col)
variable {n : ℕ}

/-- The half-column translate in coefficient coordinates. -/
def halfShift (j : Fin n) : Fin n → ℝ := Pi.single j (1/2 : ℝ)

/-- Integral coordinates of twice the half-column translate. -/
def parityColumn (j : Fin n) (z : Fin n → ℤ) : Fin n → ℤ :=
  fun i => 2 * z i + if i = j then 1 else 0

/-- Ban93 (2.2), the selected test shift belongs to the fundamental coefficient cell. -/
theorem halfShift_mem (j i : Fin n) : halfShift j i ∈ Set.Ico 0 1 := by
  rcases eq_or_ne i j with rfl | h
  · norm_num [halfShift]
  · simp [halfShift, h]

/-- Ban93 (2.1), comparison with an actual nonzero vector in the frozen first infimum. -/
theorem lambda1_le_length (B : RationalBasis n) {v : Fin n → ℚ}
    (hv : v ∈ lattice B) (hv0 : v ≠ 0) : lambda1 B ≤ FasterSVP.GDD26.norm v := by
  unfold lambda1
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨w, _, _, rfl⟩
    exact Real.sqrt_nonneg _
  · exact ⟨v, hv, hv0, rfl⟩

/-- Ban93 (2.1), positive first minimum from the project's attained Euclidean shortest vector. -/
theorem lambda1_pos (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) : 0 < lambda1 B := by
  obtain ⟨v, hv⟩ := FasterSVP.GDD26.A4Math.exists_isShortest B hn
    (Matrix.linearIndependent_cols_of_det_ne_zero hB)
  rw [← FasterSVP.GDD26.A4Math.isShortest_norm_eq_lambda1 hv, ← FasterSVP.GDD26.A4Math.norm_toE]
  apply norm_pos_iff.mpr
  intro he
  exact hv.2.1 ((realEmbedding_eq_zero_iff v).mp (congrArg WithLp.ofLp he))

/-- Ban93 (2.1), the dual gap for every nonzero integer index in the Poisson series. -/
theorem lambda1_le_radius (B : RationalBasis n) (hB : B.det ≠ 0) {z : Fin n → ℤ} (hz : z ≠ 0) :
    lambda1 B ≤ radius B 0 z := by
  rw [radius_zero_shift]
  apply lambda1_le_length B ⟨z, rfl⟩
  intro h
  exact hz (latticeMap_injective hB (h.trans (map_zero (latticeMap B)).symm))

/-- Ban93 (2.1), a rationally independent family bounds the frozen last infimum. -/
theorem lambdaN_le_family (B : RationalBasis n) (hn : 1 ≤ n) (v : Fin n → Fin n → ℚ)
    (hv : ∀ j, v j ∈ lattice B) (hli : LinearIndependent ℚ v) {R : ℝ}
    (hR : ∀ j, FasterSVP.GDD26.norm (v j) ≤ R) : lambdaN B ≤ R := by
  unfold lambdaN FasterSVP.GDD26.succMin
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨w, _, _, hw⟩
    exact le_trans (Real.sqrt_nonneg _) (hw ⟨0, by omega⟩)
  · exact ⟨v, hv, hli, hR⟩

/-- Ban93 (2.1), endpoint specialization of the elementary last-minimum/covering comparison. -/
theorem parity_length (B : RationalBasis n) (j : Fin n) (z : Fin n → ℤ) :
    FasterSVP.GDD26.norm (latticeMap B (parityColumn j z)) = 2 * radius B (halfShift j) z := by
  have hcoeff : (fun i => ((parityColumn j z i : ℤ) : ℝ) + (0 : Fin n → ℝ) i) =
      (2 : ℝ) • (fun i => (z i : ℝ) + halfShift j i) := by
    funext i
    rcases eq_or_ne i j with rfl | h
    · simp [parityColumn, halfShift]; ring
    · simp [parityColumn, halfShift, h]
  rw [← radius_zero_shift, radius, hcoeff]
  simp [radius, physical, Matrix.mulVec_smul, norm_smul]

/-- Ban93 (2.1), endpoint linear algebra: the doubled test vectors are independent modulo two. -/
theorem parity_independent (B : RationalBasis n) (hB : B.det ≠ 0) (z : Fin n → Fin n → ℤ) :
    LinearIndependent ℚ (fun j => latticeMap B (parityColumn j (z j))) := by
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => parityColumn j (z j) i
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hm : A.map (fun t : ℤ => (t : ZMod 2)) = 1 := by
    ext i j
    change ((parityColumn j (z j) i : ℤ) : ZMod 2) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j
    by_cases hij : i = j <;> simp [parityColumn, Matrix.one_apply, hij, htwo]
  have hd : A.det ≠ 0 := by
    intro hz
    have he := Int.cast_det (R := ZMod 2) A
    rw [hm, hz, Int.cast_zero, Matrix.det_one] at he
    exact zero_ne_one he
  have hQ : (A.map (fun t : ℤ => (t : ℚ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hd
  exact Matrix.linearIndependent_cols_of_det_ne_zero (A := B * A.map (fun t : ℤ => (t : ℚ)))
    (by rw [Matrix.det_mul]; exact mul_ne_zero hB hQ)

/-- Ban93 (2.1), the rank-one case using the primal and reciprocal columns. -/
theorem rank_one (B : RationalBasis 1) (hB : B.det ≠ 0) :
    lambdaN B * lambda1 (Analysis.dualBasis B) ≤ 1 := by
  let D := Analysis.dualBasis B
  have hL := lambdaN_le_family B (by decide) (col B) (FasterSVP.GDD26.A4Math.col_mem_lattice B)
    (Matrix.linearIndependent_cols_of_det_ne_zero hB) (R := FasterSVP.GDD26.norm (col B 0))
    (fun i => (congrArg (fun j => FasterSVP.GDD26.norm (col B j)) (Subsingleton.elim i 0)).le)
  have hfirst := lambda1_le_length D (FasterSVP.GDD26.A4Math.col_mem_lattice D 0)
    ((Matrix.linearIndependent_cols_of_det_ne_zero (Analysis.dualBasis_det_ne_zero hB)).ne_zero 0)
  have hp : B 0 0 * D 0 0 = 1 := by
    simpa [Matrix.mul_apply, D] using
      congrArg (fun M : RationalBasis 1 => M 0 0) (Analysis.transpose_mul_dualBasis B hB)
  have he (v : Fin 1 → ℚ) : FasterSVP.GDD26.norm v = |(v 0 : ℝ)| := by
    simp [FasterSVP.GDD26.norm, FasterSVP.GDD26.normSq, Real.sqrt_sq_eq_abs]
  calc
    _ ≤ FasterSVP.GDD26.norm (col B 0) * FasterSVP.GDD26.norm (col D 0) :=
      mul_le_mul hL hfirst (FasterSVP.GDD26.lambda1_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 := by simp only [he, col, ← abs_mul, ← Rat.cast_mul, hp, Rat.cast_one, abs_one]

end LinftySVP.Layered.Proofs.Banaszczyk
