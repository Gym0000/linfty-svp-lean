import LinftySVP.Analysis.BoxPeriodization
import LinftySVP.Preprocessing.Geometry
import LinftySVP.Literature.GeometryOfNumbers
import LinftySVP.Algorithm.Schedule

/-!
# The sinc obstruction to a short dual vector

Uses the public T03 normalized sinc and actual dual-lattice series.
The scalar and product inequalities contain no literature assumptions.
-/

noncomputable section

namespace LinftySVP.Superlattice

open scoped BigOperators
open Analysis

theorem sinc_lower (x : ℝ) : 1 - x ^ 2 / 6 ≤ Real.sinc x := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    simpa using this
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [Real.sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
  nlinarith [Real.sin_ge_sub_cube hx.le]

theorem sinc_sq_lower (x : ℝ) (hx : x ^ 2 ≤ 6) :
    1 - x ^ 2 / 3 ≤ Real.sinc x ^ 2 := by
  have h := sinc_lower x
  nlinarith [sq_nonneg (x ^ 2 / 6)]

theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hai := ha i (Finset.mem_insert_self _ _)
    have hbi := hb i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hsum : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j hj =>
      ha j (Finset.mem_insert_of_mem hj)
    nlinarith

/-- The squared Euclidean norm is expressed as a coordinate sum to avoid
confusing the public Pi infinity norm with the Euclidean norm. -/
theorem sincWeight_lower_of_sum_sq {n : ℕ} (ell : ℝ) (ξ : Fin n → ℝ)
    (hsmall : ell ^ 2 * ∑ i, ξ i ^ 2 ≤ 1 / 16) :
    1 - Real.pi ^ 2 / 3 * ell ^ 2 * (∑ i, ξ i ^ 2) ≤ sincWeight ell ξ ∧
      (1 / 2 : ℝ) < sincWeight ell ξ := by
  have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hcoord (i : Fin n) : (ell * ξ i) ^ 2 ≤ 1 / 16 := by
    have hs : ξ i ^ 2 ≤ ∑ j, ξ j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (ξ j)) (Finset.mem_univ i)
    nlinarith
  let a : Fin n → ℝ := fun i => (Real.pi * (ell * ξ i)) ^ 2 / 3
  have ha (i : Fin n) : 0 ≤ a i := by dsimp [a]; positivity
  have hb (i : Fin n) : a i ≤ 1 := by
    dsimp [a]
    have := mul_le_mul_of_nonneg_left (hcoord i) (sq_nonneg Real.pi)
    nlinarith [sq_nonneg (ell * ξ i)]
  have hf (i : Fin n) : 1 - a i ≤ normalizedSinc (ell * ξ i) ^ 2 := by
    apply sinc_sq_lower
    have := hb i
    dsimp [a] at this
    linarith
  have hp := one_sub_sum_le_prod Finset.univ a (fun i _ => ha i) (fun i _ => hb i)
  have hprod : (∏ i, (1 - a i)) ≤ sincWeight ell ξ := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact sub_nonneg.mpr (hb i)
    · intro i _
      exact hf i
  have hsum : ∑ i, a i = Real.pi ^ 2 / 3 * ell ^ 2 * ∑ i, ξ i ^ 2 := by
    dsimp [a]
    simp_rw [mul_pow]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum] at hp
  have hlower := hp.trans hprod
  refine ⟨hlower, lt_of_lt_of_le ?_ hlower⟩
  nlinarith

theorem sincWeight_lower_of_euclidean {n : ℕ} {ell : ℝ} (hell : 0 < ell)
    (ξ : Fin n → ℚ) (hsmall : ell * FasterSVP.GDD26.norm ξ ≤ 1 / 4) :
    1 - Real.pi ^ 2 / 3 * ell ^ 2 * FasterSVP.GDD26.norm ξ ^ 2 ≤
        sincWeight ell (realEmbedding ξ) ∧
      (1 / 2 : ℝ) < sincWeight ell (realEmbedding ξ) := by
  have hnorm : FasterSVP.GDD26.norm ξ ^ 2 = ∑ i, realEmbedding ξ i ^ 2 := by
    rw [← FasterSVP.GDD26.A4Math.norm_toE, EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hnorm]
  apply sincWeight_lower_of_sum_sq
  have h0 : 0 ≤ ell * FasterSVP.GDD26.norm ξ :=
    mul_nonneg hell.le (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (ell * FasterSVP.GDD26.norm ξ - 1 / 4)]

/-- Convergence is supplied by L6 before bounding one term of the real series. -/
theorem no_short_dual_of_theta {n : ℕ} (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) {ell : ℝ} (hell : 0 < ell)
    (hTheta : theta B ell ≤ 1 / 2) {ξ : Fin n → ℚ}
    (hξ : ξ ∈ lattice (dualBasis B)) (hξ0 : ξ ≠ 0) :
    1 / 4 < ell * FasterSVP.GDD26.norm ξ := by
  by_contra h
  have hw := (sincWeight_lower_of_euclidean hell ξ (le_of_not_gt h)).2
  have ht := (summable_thetaTerm L6 B hB ell hell).le_tsum
    (⟨ξ, hξ⟩ : lattice (dualBasis B)) (fun i _ => thetaTerm_nonneg B ell i)
  change thetaTerm B ell ⟨ξ, hξ⟩ ≤ theta B ell at ht
  rw [thetaTerm, ite_eq_right hξ0] at ht
  linarith

theorem dyadic_le_quarter {h : ℕ} (hh : 2 ≤ h) :
    1 / (2 : ℝ) ^ h ≤ 1 / 4 := by
  have hp : (4 : ℝ) ≤ 2 ^ h := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hh)
  exact (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)).mpr
    (by simpa using hp)

/-- Attainment is reused from the frozen rational Euclidean lattice API. -/
theorem dual_lambda1_lower_of_theta {n : ℕ} (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    {ell : ℝ} (hell : 0 < ell) (hTheta : theta B ell ≤ 1 / 2) :
    1 / 4 < ell * FasterSVP.GDD26.lambda1 (dualBasis B) := by
  obtain ⟨ξ, hξ⟩ := FasterSVP.GDD26.A4Math.exists_isShortest (dualBasis B) hn
    (Matrix.linearIndependent_cols_of_det_ne_zero (dualBasis_det_ne_zero hB))
  have ht := no_short_dual_of_theta L6 B hB hell hTheta hξ.1 hξ.2.1
  rwa [FasterSVP.GDD26.A4Math.isShortest_norm_eq_lambda1 hξ] at ht

/-- The paper's last Euclidean minimum bound follows from the actual sinc
series and precisely the approved L5 transference input. -/
theorem lambdaN_lt_of_theta {n : ℕ} (L6 : Literature.BoxPeriodization)
    (L5 : Literature.EuclideanTransference) (B : RationalBasis n)
    (hn : 1 ≤ n) (hB : B.det ≠ 0) {ell : ℝ} (hell : 0 < ell)
    (hTheta : theta B ell ≤ 1 / 2) :
    FasterSVP.GDD26.lambdaN B < 4 * n * ell := by
  have hd := dual_lambda1_lower_of_theta L6 B hn hB hell hTheta
  have ht := L5.transference n B hn hB
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdpos : 0 < FasterSVP.GDD26.lambda1 (dualBasis B) := by nlinarith
  by_contra h
  have hge : 4 * n * ell ≤ FasterSVP.GDD26.lambdaN B := le_of_not_gt h
  have hmul := mul_le_mul_of_nonneg_right hge hdpos.le
  have hs : (n : ℝ) < (4 * n * ell) * FasterSVP.GDD26.lambda1 (dualBasis B) := by
    calc
      (n : ℝ) = (4 * n) * (1 / 4) := by ring
      _ < (4 * n) * (ell * FasterSVP.GDD26.lambda1 (dualBasis B)) :=
        mul_lt_mul_of_pos_left hd (by positivity)
      _ = _ := by ring
  linarith

/-- The deterministic coordinate radius checked before starting the tree. -/
def startingCellRadius (n : ℕ) (ell : ℝ) : ℝ :=
  4 * (n : ℝ) ^ 3 * Preprocessing.reductionFactor n * ell

theorem basis_check_of_theta {n : ℕ} (L6 : Literature.BoxPeriodization)
    (L5 : Literature.EuclideanTransference) {B C : RationalBasis n}
    (hn : 1 ≤ n) (hB : B.det ≠ 0) (hC : Preprocessing.Geometry B C)
    {ell : ℝ} (hell : 0 < ell) (hTheta : theta B ell ≤ 1 / 2) :
    Preprocessing.columnRadius C ≤ startingCellRadius n ell :=
  hC.columnRadius_le_Fmax (lambdaN_lt_of_theta L6 L5 B hn hB hell hTheta).le

theorem basis_check_of_dyadic_theta {n h : ℕ} (L6 : Literature.BoxPeriodization)
    (L5 : Literature.EuclideanTransference) {B C : RationalBasis n}
    (hn : 1 ≤ n) (hB : B.det ≠ 0) (hC : Preprocessing.Geometry B C)
    {ell : ℝ} (hell : 0 < ell) (hh : 2 ≤ h)
    (hTheta : theta B ell ≤ 1 / (2 : ℝ) ^ h) :
    Preprocessing.columnRadius C ≤ startingCellRadius n ell :=
  basis_check_of_theta L6 L5 hn hB hC hell
    (hTheta.trans ((dyadic_le_quarter hh).trans (by norm_num)))

/-- An exact finite maximum of rational coordinates. This introduces no new
norm convention: its real value is proved to be the public `infNorm`. -/
def exactInfNorm {n : ℕ} (v : Fin n → ℚ) : ℚ≥0 :=
  Finset.univ.sup (fun i => (⟨|v i|, abs_nonneg _⟩ : ℚ≥0))

theorem exactInfNorm_eq {n : ℕ} (v : Fin n → ℚ) :
    (exactInfNorm v : ℝ) = infNorm v := by
  apply le_antisymm
  · cases n with
    | zero =>
      have hz : exactInfNorm v = 0 := rfl
      rw [hz, NNRat.cast_zero]
      exact infNorm_nonneg v
    | succ n =>
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
        (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
        (fun i => (⟨|v i|, abs_nonneg _⟩ : ℚ≥0))
      calc
        (exactInfNorm v : ℝ) = ((⟨|v i|, abs_nonneg _⟩ : ℚ≥0) : ℝ) :=
          congrArg (fun q : ℚ≥0 => (q : ℝ)) hi
        _ = |(v i : ℝ)| := by simp only [Rat.cast_abs]
        _ ≤ infNorm v := abs_coord_le_infNorm v i
  · apply (infNorm_le_iff (by positivity)).mpr
    intro i
    have h : (⟨|v i|, abs_nonneg _⟩ : ℚ≥0) ≤ exactInfNorm v :=
      Finset.le_sup (f := fun j => (⟨|v j|, abs_nonneg _⟩ : ℚ≥0)) (Finset.mem_univ i)
    have h' : ((⟨|v i|, abs_nonneg _⟩ : ℚ≥0) : ℝ) ≤ (exactInfNorm v : ℝ) := by
      exact_mod_cast h
    simpa only [NNRat.cast_mk, Rat.cast_abs] using h'

/-- A rational certificate for the column-radius test. -/
def exactColumnRadius {n : ℕ} (B : RationalBasis n) : ℚ≥0 :=
  ∑ j, exactInfNorm (FasterSVP.GDD26.col B j)

theorem exactColumnRadius_eq {n : ℕ} (B : RationalBasis n) :
    (exactColumnRadius B : ℝ) = Preprocessing.columnRadius B := by
  simp only [exactColumnRadius, NNRat.cast_sum, exactInfNorm_eq,
    Preprocessing.columnRadius]

/-- Exact rational comparisons suffice; no comparison of arbitrary reals is
needed for the basis check on rational input. -/
theorem exact_basis_check_iff {n : ℕ} (B : RationalBasis n) (ell : ℚ≥0) :
    exactColumnRadius B ≤ 4 * (n : ℚ≥0) ^ 3 * (2 * (n + 1)) * ell ↔
      Preprocessing.columnRadius B ≤ startingCellRadius n ell := by
  rw [← exactColumnRadius_eq]
  change _ ↔ (exactColumnRadius B : ℝ) ≤ 4 * (n : ℝ) ^ 3 *
    Preprocessing.reductionFactor n * (ell : ℝ)
  rw [Preprocessing.reductionFactor]
  exact_mod_cast (Iff.rfl :
    exactColumnRadius B ≤ 4 * (n : ℚ≥0) ^ 3 * (2 * (n + 1)) * ell ↔ _)

end LinftySVP.Superlattice
