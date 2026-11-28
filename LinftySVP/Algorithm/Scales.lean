import LinftySVP.Algorithm.Parameters
import LinftySVP.Superlattice.StartingWidth
import LinftySVP.Preprocessing.MatrixEncoding

/-!
# Rational scale bounds and a finite multiplicative grid

All data used to generate the grid are rational or natural. The shortest
length occurs only in the coverage proof. The arithmetic formulas below are
not a RAM implementation: instruction and workspace costs belong to T23.
-/

namespace LinftySVP.Algorithm

open scoped BigOperators
open FasterSVP.GDD26 (encRat size)

variable {n : ℕ}

/-- Exact rational matrix inverse, avoiding the noncomputable `Ring.inverse`. -/
def rationalInverse (B : RationalBasis n) : RationalBasis n :=
  B.det⁻¹ • B.adjugate

theorem rationalInverse_eq (B : RationalBasis n) : rationalInverse B = B⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

/-- Exact maximum absolute coordinate, including the empty-vector convention. -/
def rationalNorm (v : Fin n → ℚ) : ℚ≥0 :=
  Finset.univ.sup fun i => ⟨|v i|, abs_nonneg _⟩

theorem rationalNorm_eq (v : Fin n → ℚ) :
    (rationalNorm v : ℝ) = infNorm v :=
  Superlattice.exactInfNorm_eq v

/-- Maximum absolute row sum, in the public column-basis convention. -/
def inverseRowBound (B : RationalBasis n) : ℚ≥0 :=
  Finset.univ.sup fun i => ∑ j, (⟨|rationalInverse B i j|, abs_nonneg _⟩ : ℚ≥0)

/-- The lower endpoint is the reciprocal of the inverse's infinity operator norm. -/
def scaleLower (B : RationalBasis n) : ℚ := (inverseRowBound B : ℚ)⁻¹

/-- The upper endpoint is the shortest input column; positive dimension is explicit. -/
def scaleUpper (B : RationalBasis n) (hn : 1 ≤ n) : ℚ≥0 :=
  Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun j => rationalNorm (fun i => B i j))

theorem row_sum_le (B : RationalBasis n) (i : Fin n) :
    (∑ j, |(rationalInverse B i j : ℝ)|) ≤ (inverseRowBound B : ℝ) := by
  have h := Finset.le_sup
    (f := fun i => ∑ j, (⟨|rationalInverse B i j|, abs_nonneg _⟩ : ℚ≥0))
    (Finset.mem_univ i)
  change (∑ j, (⟨|rationalInverse B i j|, abs_nonneg _⟩ : ℚ≥0)) ≤ inverseRowBound B at h
  have hq := NNRat.coe_le_coe.mpr h
  have hq' : (∑ j, |rationalInverse B i j|) ≤ (inverseRowBound B : ℚ) := by
    have hs : NNRat.coeHom (∑ j, (⟨|rationalInverse B i j|, abs_nonneg _⟩ : ℚ≥0)) =
        ∑ j, |rationalInverse B i j| :=
      map_sum NNRat.coeHom (fun j : Fin n =>
        (⟨|rationalInverse B i j|, abs_nonneg _⟩ : ℚ≥0)) Finset.univ
    exact hs.symm.trans_le hq
  exact_mod_cast hq'

theorem mulVec_infNorm_le (B : RationalBasis n) (v : Fin n → ℚ) :
    infNorm ((rationalInverse B).mulVec v) ≤ (inverseRowBound B : ℝ) * infNorm v := by
  apply (infNorm_le_iff (by positivity [infNorm_nonneg v])).mpr
  intro i
  change |((∑ j, rationalInverse B i j * v j : ℚ) : ℝ)| ≤ _
  push_cast
  calc
    |∑ j, (rationalInverse B i j : ℝ) * v j| ≤
        ∑ j, |(rationalInverse B i j : ℝ) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(rationalInverse B i j : ℝ)| * infNorm v := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_infNorm v j) (abs_nonneg _)
    _ = (∑ j, |(rationalInverse B i j : ℝ)|) * infNorm v :=
      (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (row_sum_le B i) (infNorm_nonneg v)

theorem inverse_mul_latticeMap (B : RationalBasis n) (hB : B.det ≠ 0)
    (z : Fin n → ℤ) :
    (rationalInverse B).mulVec (latticeMap B z) = fun i => (z i : ℚ) := by
  rw [rationalInverse_eq, latticeMap_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]

theorem integer_infNorm_ge_one {z : Fin n → ℤ} (hz : z ≠ 0) :
    (1 : ℝ) ≤ infNorm (fun i => (z i : ℚ)) := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have h1R : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast (Int.one_le_abs hi)
  exact h1R.trans (by simpa using abs_coord_le_infNorm (fun j => (z j : ℚ)) i)

theorem inverseRowBound_pos (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) : 0 < inverseRowBound B := by
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_lattice B hn hB
  obtain ⟨z, rfl⟩ := (mem_lattice_iff B v).mp hv
  have hz : z ≠ 0 := by intro h; apply hv0; rw [h]; exact map_zero _
  have h := mulVec_infNorm_le B (latticeMap B z)
  rw [inverse_mul_latticeMap B hB] at h
  have h1 := integer_infNorm_ge_one hz
  have hpos : (0 : ℝ) < inverseRowBound B := by
    by_contra! hle
    have hzero : (inverseRowBound B : ℝ) = 0 := le_antisymm hle (by positivity)
    rw [hzero, zero_mul] at h
    linarith
  exact_mod_cast hpos

theorem scaleLower_pos (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    0 < scaleLower B := by
  unfold scaleLower
  exact inv_pos.mpr (by exact_mod_cast inverseRowBound_pos B hn hB)

theorem scaleLower_le_shortestLength (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) : (scaleLower B : ℝ) ≤ shortestLength B := by
  obtain ⟨v, hv, hv0, hvlen⟩ := shortestLength_attained B hn hB
  obtain ⟨z, rfl⟩ := (mem_lattice_iff B v).mp hv
  have h := mulVec_infNorm_le B (latticeMap B z)
  rw [inverse_mul_latticeMap B hB, hvlen] at h
  have h1 := (integer_infNorm_ge_one (by (intro h; apply hv0; rw [h]; exact map_zero _))).trans h
  have hpos : (0 : ℝ) < inverseRowBound B := by
    exact_mod_cast inverseRowBound_pos B hn hB
  simpa [scaleLower, one_div] using (div_le_iff₀ hpos).mpr (by nlinarith :
    (1 : ℝ) ≤ shortestLength B * (inverseRowBound B : ℝ))

theorem column_ne_zero (B : RationalBasis n) (hB : B.det ≠ 0) (j : Fin n) :
    (fun i => B i j) ≠ 0 := by
  classical
  intro h
  have he : latticeMap B (Pi.single j 1) = 0 := by
    convert h using 1
    ext i
    simp [latticeMap_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  have := congrFun (latticeMap_injective hB (he.trans (map_zero (latticeMap B)).symm)) j
  simp at this

theorem shortestLength_le_scaleUpper (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) : shortestLength B ≤ (scaleUpper B hn : ℝ) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    (fun j => rationalNorm (fun i => B i j))
  unfold scaleUpper
  rw [hj, rationalNorm_eq]
  apply shortestLength_le_infNorm ?_ (column_ne_zero B hB j)
  refine ⟨Pi.single j 1, ?_⟩
  classical
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

theorem scaleUpper_pos (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    0 < scaleUpper B hn := by
  exact_mod_cast ((shortestLength_pos B hn hB).trans_le (shortestLength_le_scaleUpper B hn hB))

/-- Rational implementation of T09's dimension-only relative error. -/
def rationalEta (n : ℕ) : ℚ := 1 / (n : ℚ) ^ 3

theorem rationalEta_eq (n : ℕ) : (rationalEta n : ℝ) = eta n := by
  simp [rationalEta, eta]

/-- The scale generator uses no shortest-vector oracle. -/
def scaleAt (B : RationalBasis n) (j : ℕ) : ℚ :=
  scaleLower B * (1 + rationalEta n) ^ j

theorem scaleAt_succ (B : RationalBasis n) (j : ℕ) :
    scaleAt B (j + 1) = (1 + rationalEta n) * scaleAt B j := by
  simp only [scaleAt, pow_succ]
  ring

theorem scaleAt_pos (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) (j : ℕ) :
    0 < scaleAt B j := by
  have he : 0 ≤ rationalEta n := by unfold rationalEta; positivity
  exact mul_pos (scaleLower_pos B hn hB) (pow_pos (by linarith) _)

/-- A polynomial exponent controlling the ratio of the endpoint magnitudes. -/
def scaleExponent (B : RationalBasis n) : ℕ := n + size B + size (rationalInverse B)

/-- An explicit finite bound; no real logarithm is evaluated by the generator. -/
def scaleSteps (B : RationalBasis n) : ℕ := n ^ 3 * scaleExponent B

theorem inverseRowBound_le (B : RationalBasis n) :
    (inverseRowBound B : ℝ) ≤ n * (2 : ℝ) ^ size (rationalInverse B) := by
  have h : inverseRowBound B ≤ (n : ℚ≥0) * 2 ^ size (rationalInverse B) := by
    apply Finset.sup_le
    intro i _
    calc
      _ ≤ ∑ _j : Fin n, (2 : ℚ≥0) ^ size (rationalInverse B) := by
        apply Finset.sum_le_sum
        intro j _
        have he : |rationalInverse B i j| ≤ (2 : ℚ) ^ size (rationalInverse B) := by
          exact_mod_cast (Preprocessing.abs_entry_lt_two_pow_size (rationalInverse B) i j).le
        exact NNRat.coe_le_coe.mp (by simpa using he)
      _ = _ := by simp
  exact_mod_cast h

theorem scaleUpper_le (B : RationalBasis n) (hn : 1 ≤ n) :
    (scaleUpper B hn : ℝ) ≤ (2 : ℝ) ^ size B := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    (fun j => rationalNorm (fun i => B i j))
  unfold scaleUpper
  rw [hj, rationalNorm_eq]
  apply (infNorm_le_iff (by positivity)).mpr
  intro i
  exact (Preprocessing.abs_entry_lt_two_pow_size B i j).le

theorem endpoint_ratio_le (B : RationalBasis n) (hn : 1 ≤ n) :
    (scaleUpper B hn : ℝ) * (inverseRowBound B : ℝ) ≤
      (2 : ℝ) ^ scaleExponent B := by
  calc
    _ ≤ (2 : ℝ) ^ size B * ((n : ℝ) * 2 ^ size (rationalInverse B)) :=
      mul_le_mul (scaleUpper_le B hn) (inverseRowBound_le B) (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ size B * (2 ^ n * 2 ^ size (rationalInverse B)) := by
      gcongr
      exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n).le
    _ = _ := by simp only [scaleExponent, pow_add]; ring

theorem ratio_pow_block_ge_two (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ≤ (1 + eta n) ^ (n ^ 3) := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ eta n by linarith [eta_nonneg n]) (n ^ 3)
  norm_num [eta, (by exact_mod_cast (show n ≠ 0 by omega))] at h
  simpa only [eta, one_div] using h

theorem scaleSteps_reaches (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    (scaleUpper B hn : ℚ) ≤ scaleAt B (scaleSteps B) := by
  have hg : (2 : ℝ) ^ scaleExponent B ≤ (1 + eta n) ^ scaleSteps B := by
    unfold scaleSteps
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (ratio_pow_block_ge_two n hn) _
  have hp : (0 : ℝ) < inverseRowBound B := by
    exact_mod_cast inverseRowBound_pos B hn hB
  have hr : (scaleUpper B hn : ℝ) ≤ (scaleAt B (scaleSteps B) : ℝ) := by
    rw [scaleAt, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_one, rationalEta_eq]
    change _ ≤ (scaleLower B : ℝ) * _
    have hlow : (scaleLower B : ℝ) = (inverseRowBound B : ℝ)⁻¹ := by
      simp [scaleLower]
    rw [hlow]
    exact (le_inv_mul_iff₀ hp).mpr (by simpa [mul_comm] using (endpoint_ratio_le B hn).trans hg)
  exact_mod_cast hr

/-- All generated candidates and all comparisons are exact rational data. -/
def scaleIndices (B : RationalBasis n) (hn : 1 ≤ n) : List ℕ :=
  (List.range (scaleSteps B + 1)).filter fun j => scaleAt B j ≤ (scaleUpper B hn : ℚ)

def scaleGrid (B : RationalBasis n) (hn : 1 ≤ n) : List ℚ :=
  (scaleIndices B hn).map (scaleAt B)

theorem mem_scaleIndices (B : RationalBasis n) (hn : 1 ≤ n) (j : ℕ) :
    j ∈ scaleIndices B hn ↔ j ≤ scaleSteps B ∧ scaleAt B j ≤ (scaleUpper B hn : ℚ) := by
  simp [scaleIndices]

theorem scaleGrid_length_le (B : RationalBasis n) (hn : 1 ≤ n) :
    (scaleGrid B hn).length ≤ scaleSteps B + 1 := by
  simp only [scaleGrid, List.length_map]
  exact (List.length_filter_le ..).trans_eq List.length_range

theorem scaleGrid_coverage (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    ∃ ell ∈ scaleGrid B hn, (ell : ℝ) ≤ shortestLength B ∧
      shortestLength B ≤ (1 + eta n) * (ell : ℝ) := by
  let P : ℕ → Prop := fun j => shortestLength B ≤ (scaleAt B j : ℝ)
  have hex : ∃ j, P j := by
    refine ⟨scaleSteps B, (shortestLength_le_scaleUpper B hn hB).trans ?_⟩
    exact_mod_cast scaleSteps_reaches B hn hB
  let J := Nat.find hex
  have hJ := Nat.find_spec hex
  have hJle : J ≤ scaleSteps B := Nat.find_min' hex (by
    exact (shortestLength_le_scaleUpper B hn hB).trans (by
      exact_mod_cast scaleSteps_reaches B hn hB))
  by_cases hzero : J = 0
  · have hEq : (scaleAt B 0 : ℝ) = shortestLength B := by
      apply le_antisymm
      · simpa [scaleAt] using scaleLower_le_shortestLength B hn hB
      · simpa only [← hzero] using hJ
    refine ⟨scaleAt B 0, ?_, hEq.le, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨0, (mem_scaleIndices B hn 0).mpr ⟨Nat.zero_le _, ?_⟩, rfl⟩
      have := hEq.le.trans (shortestLength_le_scaleUpper B hn hB)
      exact_mod_cast this
    · rw [hEq]
      exact le_mul_of_one_le_left (shortestLength_nonneg B) (by linarith [eta_nonneg n])
  · have hprev : (scaleAt B (J - 1) : ℝ) < shortestLength B := by
      exact lt_of_not_ge (Nat.find_min hex (by omega : J - 1 < J))
    refine ⟨scaleAt B (J - 1), ?_, hprev.le, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨J - 1, (mem_scaleIndices B hn _).mpr ⟨by omega, ?_⟩, rfl⟩
      exact_mod_cast hprev.le.trans (shortestLength_le_scaleUpper B hn hB)
    · have hJs : J = (J - 1) + 1 := by omega
      change shortestLength B ≤ (scaleAt B J : ℝ) at hJ
      rw [hJs, scaleAt_succ, Rat.cast_mul, Rat.cast_add, Rat.cast_one, rationalEta_eq] at hJ
      exact hJ

theorem inverse_size_polynomial (B : RationalBasis n) (hn : 1 ≤ n) :
    size (rationalInverse B) ≤ 52 * size B ^ 4 := by
  rw [rationalInverse_eq]
  simpa using Preprocessing.size_inv_polynomial (s := size B) (c := 1) (e := 1) B
    (hn.trans (Preprocessing.Encoding.basis_dim_le_size B)) (by decide)
    (Preprocessing.Encoding.basis_dim_le_size B) (by simp)

/-- Uniform count bound in the exact input encoding used by the final specification. -/
theorem scaleSteps_polynomial (B : RationalBasis n) (hn : 1 ≤ n) :
    scaleSteps B ≤ 54 * (n + size B + 1) ^ 7 := by
  let s := n + size B + 1
  have hs : 1 ≤ s := by omega
  have hnS : n ≤ s := by omega
  have hsize : size B ≤ s := by omega
  have hn4 : n ≤ s ^ 4 := hnS.trans (by
    simpa using Nat.pow_le_pow_right hs (show 1 ≤ 4 by decide))
  have hb4 : size B ≤ s ^ 4 := hsize.trans (by
    simpa using Nat.pow_le_pow_right hs (show 1 ≤ 4 by decide))
  have hi := (inverse_size_polynomial B hn).trans (Nat.mul_le_mul_left 52
    (Nat.pow_le_pow_left hsize 4))
  have hE : scaleExponent B ≤ 54 * s ^ 4 := by unfold scaleExponent; omega
  have hmul := Nat.mul_le_mul (Nat.pow_le_pow_left hnS 3) hE
  simpa only [scaleSteps, ← pow_add, show 3 + 4 = 7 from rfl,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul

/-! ## Encoding lengths of every candidate, including incorrect scales -/

theorem encRat_nat_length_le (a : ℕ) :
    (encRat (a : ℚ)).length ≤ 2 * a + 5 := by
  simp only [Preprocessing.Encoding.encRat_length, Rat.num_natCast, Rat.den_natCast,
    Int.natAbs_natCast, Nat.size_one]
  have hs : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

theorem encRat_pow_length_le (r : ℚ) (j : ℕ) :
    (encRat (r ^ j)).length ≤ j * (encRat r).length + 7 := by
  induction j with
  | zero => norm_num [Preprocessing.Encoding.encRat_length]
  | succ j ih =>
    have hm := Preprocessing.Encoding.encRat_mul_length_le (r ^ j) r
    rw [pow_succ]
    simp only [Nat.succ_mul] at *
    omega

theorem inverseRowBound_encoding_le (B : RationalBasis n) (hn : 1 ≤ n) :
    (encRat (inverseRowBound B : ℚ)).length ≤
      2 * n + 6 * size (rationalInverse B) + 7 := by
  let A := rationalInverse B
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    (fun i => ∑ j, (⟨|A i j|, abs_nonneg _⟩ : ℚ≥0))
  have he : (inverseRowBound B : ℚ) = ∑ j, |A i j| := by
    have hiQ := congrArg NNRat.coeHom hi
    have hs : NNRat.coeHom (∑ j, (⟨|A i j|, abs_nonneg _⟩ : ℚ≥0)) =
        ∑ j, |A i j| := by
      exact map_sum NNRat.coeHom (fun j : Fin n =>
        (⟨|A i j|, abs_nonneg _⟩ : ℚ≥0)) Finset.univ
    exact hiQ.trans hs
  have hden : (∑ j, |A i j|).den ∣ FasterSVP.GDD26.denLcm A := by
    apply Preprocessing.sum_den_dvd
    intro j _
    simpa [FasterSVP.GDD26.denLcm] using Matrix.den_dvd_iff.mp (dvd_refl A.den) i j
  have hmag : |((∑ j, |A i j| : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (n + size A) := by
    push_cast
    rw [abs_of_nonneg (Finset.sum_nonneg (by intro j _; exact abs_nonneg _))]
    calc
      _ ≤ ∑ _j : Fin n, (2 : ℝ) ^ size A :=
        Finset.sum_le_sum fun j _ => (Preprocessing.abs_entry_lt_two_pow_size A i j).le
      _ = (n : ℝ) * (2 : ℝ) ^ size A := by simp
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ size A := by
        gcongr
        exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n).le
      _ = _ := (pow_add _ _ _).symm
  have hb := Preprocessing.encRat_length_le_of_abs_le_pow
    (∑ j, |A i j|) (FasterSVP.GDD26.denLcm A) (n + size A)
    (FasterSVP.GDD26.denLcm_pos A) hden hmag
  have hd := Preprocessing.Encoding.denLcm_size_le A
  rw [he]
  change (encRat (∑ j, |A i j|)).length ≤ 2 * n + 6 * size A + 7
  omega

theorem scaleLower_encoding_le (B : RationalBasis n) (hn : 1 ≤ n) :
    (encRat (scaleLower B)).length ≤ 2 * n + 6 * size (rationalInverse B) + 7 := by
  rw [scaleLower, Preprocessing.encRat_inv_length]
  exact inverseRowBound_encoding_le B hn

theorem scaleRatio_encoding_le (n : ℕ) (hn : 1 ≤ n) :
    (encRat (1 + rationalEta n)).length ≤ 4 * n ^ 3 + 12 := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : 1 + rationalEta n = ((n ^ 3 + 1 : ℕ) : ℚ) * ((n ^ 3 : ℕ) : ℚ)⁻¹ := by
    push_cast
    unfold rationalEta
    field_simp
  rw [he]
  have hm := Preprocessing.Encoding.encRat_mul_length_le
    ((n ^ 3 + 1 : ℕ) : ℚ) (((n ^ 3 : ℕ) : ℚ)⁻¹)
  rw [Preprocessing.encRat_inv_length] at hm
  have ha := encRat_nat_length_le (n ^ 3 + 1)
  have hb := encRat_nat_length_le (n ^ 3)
  omega

theorem scaleAt_encoding_le (B : RationalBasis n) (hn : 1 ≤ n) (j : ℕ) :
    (encRat (scaleAt B j)).length ≤
      2 * n + 6 * size (rationalInverse B) + 7 + j * (4 * n ^ 3 + 12) + 7 := by
  have hm := Preprocessing.Encoding.encRat_mul_length_le
    (scaleLower B) ((1 + rationalEta n) ^ j)
  have hp := encRat_pow_length_le (1 + rationalEta n) j
  have hr := Nat.mul_le_mul_left j (scaleRatio_encoding_le n hn)
  have hl := scaleLower_encoding_le B hn
  change (encRat (scaleLower B * (1 + rationalEta n) ^ j)).length ≤ _
  omega

/-- Uniform polynomial bound for all grid candidates; no good-scale premise occurs. -/
theorem scaleAt_encoding_polynomial (B : RationalBasis n) (hn : 1 ≤ n)
    (j : ℕ) (hj : j ≤ scaleSteps B) :
    (encRat (scaleAt B j)).length ≤
      2 * n + 312 * size B ^ 4 + 14 +
        54 * (n + size B + 1) ^ 7 * (4 * n ^ 3 + 12) := by
  have hl := scaleAt_encoding_le B hn j
  have hi := Nat.mul_le_mul_left 6 (inverse_size_polynomial B hn)
  have hm := Nat.mul_le_mul_right (4 * n ^ 3 + 12)
    (hj.trans (scaleSteps_polynomial B hn))
  omega

theorem scaleGrid_encoding_polynomial (B : RationalBasis n) (hn : 1 ≤ n)
    (ell : ℚ) (hell : ell ∈ scaleGrid B hn) :
    (encRat ell).length ≤ 2 * n + 312 * size B ^ 4 + 14 +
      54 * (n + size B + 1) ^ 7 * (4 * n ^ 3 + 12) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hell
  exact scaleAt_encoding_polynomial B hn j ((mem_scaleIndices B hn j).mp hj).1

/-! ## Widths and prime targets on every candidate scale -/

theorem encRat_abs_length (r : ℚ) : (encRat |r|).length = (encRat r).length := by
  simp [Preprocessing.Encoding.encRat_length, Int.natAbs_abs]

/-- Exact rational implementation of the public schedule, with no new schedule. -/
def rationalWidth (n : ℕ) (ell : ℚ) (j : ℕ) : ℚ :=
  (1 + rationalEta n) * (20 / 19 : ℚ) ^ j * ell

theorem rationalWidth_eq (n : ℕ) (ell : ℚ) (j : ℕ) :
    (rationalWidth n ell j : ℝ) = width n ell j := by
  simp [rationalWidth, width, widthRatio, rationalEta_eq, gamma]

theorem rationalWidth_encoding_le (n : ℕ) (hn : 1 ≤ n) (ell : ℚ) (j : ℕ) :
    (encRat (rationalWidth n ell j)).length ≤
      4 * n ^ 3 + 12 + 23 * j + 7 + (encRat ell).length := by
  have h1 := Preprocessing.Encoding.encRat_mul_length_le
    (1 + rationalEta n) ((20 / 19 : ℚ) ^ j)
  have h2 := Preprocessing.Encoding.encRat_mul_length_le
    ((1 + rationalEta n) * (20 / 19 : ℚ) ^ j) ell
  have hp := encRat_pow_length_le (20 / 19 : ℚ) j
  have hc : (encRat (20 / 19 : ℚ)).length = 23 := by
    norm_num [Preprocessing.Encoding.encRat_length]
    decide
  have hr := scaleRatio_encoding_le n hn
  unfold rationalWidth
  rw [hc] at hp
  omega

/-- The paper's `P₀`, before a prime is selected; rational on every candidate. -/
def primeTarget (B : RationalBasis n) (ell : ℚ) : ℚ :=
  (9 / 8 : ℚ) ^ n * |B.det| / ell ^ n * 2 ^ (4 * h n)

theorem primeTarget_real (B : RationalBasis n) (ell : ℚ) :
    (primeTarget B ell : ℝ) =
      (9 / 8 : ℝ) ^ n * covolume B / (ell : ℝ) ^ n * 2 ^ (4 * h n) := by
  simp [primeTarget, covolume]

/-- An explicit polynomial for the determinant's canonical encoding. -/
def determinantEncodingBound (B : RationalBasis n) : ℕ :=
  2 * (n * n + n * size B) + 4 * (n * (size B + 1) + 1) + 3

theorem determinant_encoding_le (B : RationalBasis n) :
    (encRat |B.det|).length ≤ determinantEncodingBound B := by
  rw [encRat_abs_length]
  have hb := Preprocessing.encRat_det_length_le B (FasterSVP.GDD26.denLcm B) (size B)
    (FasterSVP.GDD26.denLcm_pos B)
    (Matrix.den_dvd_iff.mp (dvd_refl B.den))
    (fun i j => (Preprocessing.abs_entry_lt_two_pow_size B i j).le)
  have hm := Nat.mul_le_mul_left n (Preprocessing.Encoding.denLcm_size_le B)
  unfold determinantEncodingBound
  omega

theorem primeTarget_encoding_le (B : RationalBasis n) (ell : ℚ) :
    (encRat (primeTarget B ell)).length ≤
      determinantEncodingBound B + 19 * n + n * (encRat ell).length + 36 * h n + 21 := by
  have h1 := Preprocessing.Encoding.encRat_mul_length_le ((9 / 8 : ℚ) ^ n) |B.det|
  have h2 := Preprocessing.Encoding.encRat_mul_length_le
    ((9 / 8 : ℚ) ^ n * |B.det|) (ell ^ n)⁻¹
  have h3 := Preprocessing.Encoding.encRat_mul_length_le
    (((9 / 8 : ℚ) ^ n * |B.det|) * (ell ^ n)⁻¹) (2 ^ (4 * h n))
  have hc := encRat_pow_length_le (9 / 8 : ℚ) n
  have hl := encRat_pow_length_le ell n
  have hpow := encRat_pow_length_le (2 : ℚ) (4 * h n)
  have hdet := determinant_encoding_le B
  have hC : (encRat (9 / 8 : ℚ)).length = 19 := by
    norm_num [Preprocessing.Encoding.encRat_length]
    decide
  have htwo : (encRat (2 : ℚ)).length = 9 := by
    decide
  rw [Preprocessing.encRat_inv_length] at h2
  rw [hC] at hc
  rw [htwo] at hpow
  change (encRat (((9 / 8 : ℚ) ^ n * |B.det|) * (ell ^ n)⁻¹ * 2 ^ (4 * h n))).length ≤ _
  omega

theorem h_polynomial (n : ℕ) : h n ≤ 8 * 32 ^ 14 * (n + 2) ^ 94 := by
  have h1 : h n ≤ 2 ^ h n := (Nat.lt_two_pow_self : h n < 2 ^ h n).le
  have h2 : 2 ^ h n ≤ 8 * 32 ^ 14 * (n + 2) ^ 94 := by
    exact_mod_cast two_pow_h_poly_bound n
  exact h1.trans h2

/-- A single polynomial in dimension and the frozen input encoding length. -/
def candidateEncodingBound (B : RationalBasis n) : ℕ :=
  2 * n + 312 * size B ^ 4 + 14 +
    54 * (n + size B + 1) ^ 7 * (4 * n ^ 3 + 12)

theorem primeTarget_candidate_encoding (B : RationalBasis n) (hn : 1 ≤ n)
    (ell : ℚ) (hell : ell ∈ scaleGrid B hn) :
    (encRat (primeTarget B ell)).length ≤
      determinantEncodingBound B + 19 * n + n * candidateEncodingBound B +
        36 * (8 * 32 ^ 14 * (n + 2) ^ 94) + 21 := by
  have he := primeTarget_encoding_le B ell
  have hl := Nat.mul_le_mul_left n (scaleGrid_encoding_polynomial B hn ell hell)
  have hh := Nat.mul_le_mul_left 36 (h_polynomial n)
  change _ ≤ determinantEncodingBound B + 19 * n + n * candidateEncodingBound B +
    36 * (8 * 32 ^ 14 * (n + 2) ^ 94) + 21
  unfold candidateEncodingBound
  omega

theorem rationalWidth_candidate_encoding (B : RationalBasis n) (hn : 1 ≤ n)
    (ell : ℚ) (hell : ell ∈ scaleGrid B hn) (j : ℕ) (hj : j ≤ computedDepth n) :
    (encRat (rationalWidth n ell j)).length ≤
      4 * n ^ 3 + 19 + 23 * (304 * (n + 1) ^ 6) + candidateEncodingBound B := by
  have he := rationalWidth_encoding_le n hn ell j
  have hl := scaleGrid_encoding_polynomial B hn ell hell
  have hj' := Nat.mul_le_mul_left 23 (hj.trans (computedDepth_le_searchBound n))
  unfold depthSearchBound at hj'
  unfold candidateEncodingBound
  omega

theorem scaleGrid_positive (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    {ell : ℚ} (hell : ell ∈ scaleGrid B hn) : 0 < ell := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hell
  exact scaleAt_pos B hn hB j

/-- Integer lower endpoint for the bounded prime search, computable by exact ceil. -/
def primeSearchLower (B : RationalBasis n) (ell : ℚ) : ℕ :=
  max 2 ⌈primeTarget B ell⌉₊

theorem primeSearchLower_ge_two (B : RationalBasis n) (ell : ℚ) :
    2 ≤ primeSearchLower B ell := le_max_left _ _

theorem primeTarget_le_searchLower (B : RationalBasis n) (ell : ℚ) :
    primeTarget B ell ≤ (primeSearchLower B ell : ℚ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈primeTarget B ell⌉₊))

theorem rat_le_num_natAbs (r : ℚ) : r ≤ (r.num.natAbs : ℚ) := by
  calc
    r ≤ |r| := le_abs_self _
    _ ≤ (r.num.natAbs : ℚ) := by
      have he : (r.num.natAbs : ℚ) = |r| * r.den := by
        calc
          (r.num.natAbs : ℚ) = |(r.num : ℚ)| := by
            rw [Nat.cast_natAbs, Int.cast_abs]
          _ = |r * r.den| := congrArg abs (Rat.mul_den_eq_num r).symm
          _ = |r| * r.den := by
            simp only [abs_mul, Nat.abs_cast]
      rw [he]
      exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast r.den_pos)

theorem primeSearchLower_integer_bound (B : RationalBasis n) (ell : ℚ) :
    primeSearchLower B ell ≤ 2 ^ ((encRat (primeTarget B ell)).length + 1) := by
  let r := primeTarget B ell
  have hlen : r.num.natAbs.size ≤ (encRat r).length := by
    rw [Preprocessing.Encoding.encRat_length]
    omega
  have hn : r.num.natAbs < 2 ^ (encRat r).length := Nat.size_le.mp hlen
  have hc : ⌈r⌉₊ ≤ r.num.natAbs := Nat.ceil_le.mpr (rat_le_num_natAbs r)
  change max 2 ⌈r⌉₊ ≤ 2 ^ ((encRat r).length + 1)
  apply max_le
  · exact (show 2 ≤ 2 ^ ((encRat r).length + 1) by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2)
        (show 1 ≤ (encRat r).length + 1 by omega))
  · exact hc.trans (hn.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Any prime-search candidate, successful or unsuccessful, has a bounded encoding. -/
theorem primeCandidate_bit_bound (B : RationalBasis n) (ell : ℚ) (p : ℕ)
    (hp : p ≤ 2 * primeSearchLower B ell) :
    Nat.clog 2 (p + 1) ≤ (encRat (primeTarget B ell)).length + 3 := by
  apply Nat.clog_le_of_le_pow
  have hy := primeSearchLower_integer_bound B ell
  rw [show (encRat (primeTarget B ell)).length + 3 =
    ((encRat (primeTarget B ell)).length + 1) + 2 by omega, pow_add]
  have hpos : 1 ≤ 2 ^ ((encRat (primeTarget B ell)).length + 1) :=
    Nat.one_le_pow _ _ (by decide)
  norm_num only [Nat.reducePow]
  omega

end LinftySVP.Algorithm
