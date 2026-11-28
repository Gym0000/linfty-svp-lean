import LinftySVP.Grid.Basic
import LinftySVP.Superlattice.Construction
import LinftySVP.Preprocessing.BasisEncoding
import LinftySVP.Algorithm.Scales

/-!
# One rational mesh for every rank-one superlattice

The mesh is fixed by the input basis, the positive integer `p`, the rational
scale `ell`, and a finite family of rational widths.  It does not inspect the
sample `u`.  The factor `6` aligns `ell / 2` and every `R j / 6`; the factor
`n ^ 10` gives the requested relative mesh size even at an incorrect scale.

These are exact arithmetic and representation results.  They do not claim an
HNF implementation, a sampler, or a RAM resource certificate.
-/

namespace LinftySVP.Implementation

open scoped BigOperators
open FasterSVP.GDD26

variable {n m : ℕ}

/-- An explicit common denominator, independent of the superlattice sample. -/
def meshDenominator (B : RationalBasis n) (p : ℕ) (ell : ℚ)
    (R : Fin m → ℚ) : ℕ :=
  6 * p * denLcm B * ell.den * (∏ j, (R j).den) * n ^ 10

/-- The common rational mesh; positivity is established from `n,p > 0`. -/
def commonMesh (B : RationalBasis n) (p : ℕ) (ell : ℚ) (R : Fin m → ℚ) : ℚ :=
  (meshDenominator B p ell R : ℚ)⁻¹

theorem meshDenominator_pos (B : RationalBasis n) (p : ℕ) (ell : ℚ)
    (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p) :
    0 < meshDenominator B p ell R := by
  unfold meshDenominator
  exact Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp)
      (denLcm_pos B)) ell.den_pos)
      (Finset.prod_pos fun j _ => (R j).den_pos)) (pow_pos hn _)

theorem commonMesh_pos (B : RationalBasis n) (p : ℕ) (ell : ℚ)
    (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p) :
    0 < commonMesh B p ell R := by
  exact inv_pos.mpr (by exact_mod_cast meshDenominator_pos B p ell R hn hp)

/-- A denominator-divisibility certificate gives an explicit integer grid index. -/
theorem mem_reciprocal_grid1_of_den_dvd (q : ℚ) (D : ℕ) (hD : 0 < D)
    (hq : q.den ∣ D) : q ∈ Grid.grid1 (D : ℚ)⁻¹ := by
  obtain ⟨k, hk⟩ := hq
  have hmul : q * (D : ℚ) = (q.num : ℚ) * k := by
    rw [hk, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
  refine ⟨q.num * (k : ℤ), ?_⟩
  push_cast
  rw [← hmul]
  field_simp

theorem scaledBasis_den_dvd_meshDenominator (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) : p * denLcm B ∣ meshDenominator B p ell R := by
  refine ⟨6 * ell.den * (∏ j, (R j).den) * n ^ 10, ?_⟩
  unfold meshDenominator
  ring

theorem halfScale_den_dvd_meshDenominator (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) : 2 * ell.den ∣ meshDenominator B p ell R := by
  refine ⟨3 * p * denLcm B * (∏ j, (R j).den) * n ^ 10, ?_⟩
  unfold meshDenominator
  ring

theorem sixthWidth_den_dvd_meshDenominator (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (j : Fin m) :
    6 * (R j).den ∣ meshDenominator B p ell R := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i : Fin m => (R i).den)
    (Finset.mem_univ j)
  refine ⟨p * denLcm B * ell.den * k * n ^ 10, ?_⟩
  unfold meshDenominator
  rw [hk]
  ring

/-- Every point of `(1/p)L` belongs to this one fixed grid. -/
theorem scaled_lattice_mem_commonGrid (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p)
    {v : Fin n → ℚ} (hv : v ∈ latticeSubgroup B) :
    (p : ℚ)⁻¹ • v ∈ Grid.grid n (commonMesh B p ell R) := by
  intro i
  apply mem_reciprocal_grid1_of_den_dvd _ _ (meshDenominator_pos B p ell R hn hp)
  apply dvd_trans _ (scaledBasis_den_dvd_meshDenominator B p ell R)
  have hd := Rat.mul_den_dvd (p : ℚ)⁻¹ (v i)
  rw [Rat.inv_natCast_den_of_pos hp] at hd
  exact hd.trans (Nat.mul_dvd_mul_left p
    (Preprocessing.entry_den_dvd_of_mem_lattice B hv i))

theorem lattice_le_commonGrid (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p) :
    latticeSubgroup B ≤ Grid.grid n (commonMesh B p ell R) := by
  intro v hv
  have h := scaled_lattice_mem_commonGrid B p ell R hn hp
    ((latticeSubgroup B).nsmul_mem hv p)
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simpa only [← Nat.cast_smul_eq_nsmul ℚ p, smul_smul, inv_mul_cancel₀ hpq,
    one_smul] using h

/-- The same grid contains every possible `T07` superlattice, including zero lifts. -/
theorem superlattice_le_commonGrid (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p)
    (u : Fin n → ℤ) :
    Superlattice.superlattice B p u ≤ Grid.grid n (commonMesh B p ell R) := by
  apply sup_le (lattice_le_commonGrid B p ell R hn hp)
  rw [AddSubgroup.zmultiples_le]
  exact scaled_lattice_mem_commonGrid B p ell R hn hp ⟨u, rfl⟩

theorem halfScale_mem_commonGrid1 (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p) :
    ell / 2 ∈ Grid.grid1 (commonMesh B p ell R) := by
  apply mem_reciprocal_grid1_of_den_dvd _ _ (meshDenominator_pos B p ell R hn hp)
  apply dvd_trans _ (halfScale_den_dvd_meshDenominator B p ell R)
  simpa only [div_eq_mul_inv, show ((2 : ℚ)⁻¹).den = 2 by norm_num,
    mul_comm] using Rat.mul_den_dvd ell (2 : ℚ)⁻¹

theorem sixthWidth_mem_commonGrid1 (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p) (j : Fin m) :
    R j / 6 ∈ Grid.grid1 (commonMesh B p ell R) := by
  apply mem_reciprocal_grid1_of_den_dvd _ _ (meshDenominator_pos B p ell R hn hp)
  apply dvd_trans _ (sixthWidth_den_dvd_meshDenominator B p ell R j)
  simpa only [div_eq_mul_inv, show ((6 : ℚ)⁻¹).den = 6 by norm_num,
    mul_comm] using Rat.mul_den_dvd (R j) (6 : ℚ)⁻¹

/-- Alignment in the division notation used in the task and downstream contracts. -/
theorem commonMesh_alignment (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p) :
    (∃ k : ℤ, ell / (2 * commonMesh B p ell R) = k) ∧
    ∀ j, ∃ k : ℤ, R j / (6 * commonMesh B p ell R) = k := by
  have hmesh := (commonMesh_pos B p ell R hn hp).ne'
  constructor
  · obtain ⟨k, hk⟩ := halfScale_mem_commonGrid1 B p ell R hn hp
    refine ⟨k, ?_⟩
    apply (div_eq_iff (mul_ne_zero (by norm_num) hmesh)).mpr
    nlinarith [hk]
  · intro j
    obtain ⟨k, hk⟩ := sixthWidth_mem_commonGrid1 B p ell R hn hp j
    refine ⟨k, ?_⟩
    apply (div_eq_iff (mul_ne_zero (by norm_num) hmesh)).mpr
    nlinarith [hk]

/-- The relative precision bound requires only a positive scale, never a good scale. -/
theorem commonMesh_div_scale_le (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p) (hell : 0 < ell) :
    commonMesh B p ell R / ell ≤ 1 / (n : ℚ) ^ 10 := by
  have hD := meshDenominator_pos B p ell R hn hp
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hdiv : ell.den * n ^ 10 ∣ meshDenominator B p ell R := by
    refine ⟨6 * p * denLcm B * (∏ j, (R j).den), ?_⟩
    unfold meshDenominator
    ring
  have hden : (ell.den : ℚ) * (n : ℚ) ^ 10 ≤ meshDenominator B p ell R := by
    exact_mod_cast Nat.le_of_dvd hD hdiv
  have hnum : (1 : ℚ) ≤ ell * ell.den := by
    rw [Rat.mul_den_eq_num]
    exact_mod_cast (show (1 : ℤ) ≤ ell.num from Rat.num_pos.mpr hell)
  have hbound : (n : ℚ) ^ 10 ≤ ell * meshDenominator B p ell R := by
    calc
      (n : ℚ) ^ 10 ≤ (ell * ell.den) * (n : ℚ) ^ 10 :=
        le_mul_of_one_le_left (by positivity) hnum
      _ = ell * ((ell.den : ℚ) * (n : ℚ) ^ 10) := by ring
      _ ≤ ell * meshDenominator B p ell R := mul_le_mul_of_nonneg_left hden hell.le
  unfold commonMesh
  rw [inv_eq_one_div, div_div]
  apply (div_le_div_iff₀ (mul_pos (by exact_mod_cast hD) hell) (pow_pos hnq 10)).mpr
  nlinarith [hbound]

private theorem mesh_natSize_prod_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∏ i ∈ s, f i).size ≤ 1 + ∑ i ∈ s, (f i).size := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Preprocessing.Encoding.natSize_mul_le _ _).trans (by omega)

private theorem mesh_natSize_pow_le (a k : ℕ) : (a ^ k).size ≤ 1 + k * a.size := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h := Preprocessing.Encoding.natSize_mul_le (a ^ k) a
    rw [Nat.succ_mul]
    omega

/-- A linear bit-size bound in the existing input encodings and width denominators. -/
theorem meshDenominator_size_le (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) :
    (meshDenominator B p ell R).size ≤
      p.size + size B + ell.den.size + (∑ j, (R j).den.size) + 10 * n.size + 6 := by
  have h₁ := Preprocessing.Encoding.natSize_mul_le 6 p
  have h₂ := Preprocessing.Encoding.natSize_mul_le (6 * p) (denLcm B)
  have h₃ := Preprocessing.Encoding.natSize_mul_le (6 * p * denLcm B) ell.den
  have h₄ := Preprocessing.Encoding.natSize_mul_le (6 * p * denLcm B * ell.den)
    (∏ j, (R j).den)
  have h₅ := Preprocessing.Encoding.natSize_mul_le
    (6 * p * denLcm B * ell.den * (∏ j, (R j).den)) (n ^ 10)
  have hB := Preprocessing.Encoding.denLcm_size_le B
  have hR := mesh_natSize_prod_le Finset.univ (fun j : Fin m => (R j).den)
  have hn := mesh_natSize_pow_le n 10
  norm_num only [show (6 : ℕ).size = 3 from rfl] at h₁
  unfold meshDenominator
  omega

theorem commonMesh_encRat_length (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p) :
    (encRat (commonMesh B p ell R)).length = 2 * (meshDenominator B p ell R).size + 5 := by
  rw [Preprocessing.Encoding.encRat_length]
  simp only [commonMesh, Rat.inv_natCast_num_of_pos (meshDenominator_pos B p ell R hn hp),
    Rat.inv_natCast_den_of_pos (meshDenominator_pos B p ell R hn hp),
    Int.natAbs_one, Nat.size_one]
  omega

theorem commonMesh_encRat_length_le (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p) :
    (encRat (commonMesh B p ell R)).length ≤
      2 * (p.size + size B + ell.den.size + (∑ j, (R j).den.size) + 10 * n.size) + 17 := by
  rw [commonMesh_encRat_length B p ell R hn hp]
  have h := meshDenominator_size_le B p ell R
  omega

/-- The same bound stated entirely in the frozen rational input encodings. -/
theorem commonMesh_encRat_length_le_inputs (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (R : Fin m → ℚ) (hn : 0 < n) (hp : 0 < p) :
    (encRat (commonMesh B p ell R)).length ≤
      2 * (p.size + size B + (encRat ell).length +
        (∑ j, (encRat (R j)).length) + 10 * n.size) + 17 := by
  have h := commonMesh_encRat_length_le B p ell R hn hp
  have hell : ell.den.size ≤ (encRat ell).length := by
    rw [Preprocessing.Encoding.encRat_length]
    omega
  have hR : (∑ j, (R j).den.size) ≤ ∑ j, (encRat (R j)).length := by
    apply Finset.sum_le_sum
    intro j _
    rw [Preprocessing.Encoding.encRat_length]
    omega
  omega

/-! ## Specialization to T19's rational realization of the unique public schedule -/

/-- The common mesh for all public levels, using T19's existing computable depth and widths. -/
def scheduledMesh (B : RationalBasis n) (p : ℕ) (ell : ℚ) : ℚ :=
  commonMesh B p ell
    (fun j : Fin (Algorithm.computedDepth n + 1) => Algorithm.rationalWidth n ell j)

/-- The executable depth gives exactly the requested levels `0,...,depth n`. -/
theorem scheduledMesh_eq_commonMesh (B : RationalBasis n) (p : ℕ) (ell : ℚ) :
    scheduledMesh B p ell = commonMesh B p ell
      (fun j : Fin (Algorithm.depth n + 1) => Algorithm.rationalWidth n ell j) := by
  exact congrArg (fun d : ℕ => commonMesh B p ell
    (fun j : Fin (d + 1) => Algorithm.rationalWidth n ell j))
    (Algorithm.computedDepth_eq_depth n)

theorem scheduledMesh_pos (B : RationalBasis n) (p : ℕ) (ell : ℚ)
    (hn : 0 < n) (hp : 0 < p) : 0 < scheduledMesh B p ell := by
  rw [scheduledMesh_eq_commonMesh]
  exact commonMesh_pos B p ell _ hn hp

theorem superlattice_le_scheduledGrid (B : RationalBasis n) (p : ℕ)
    (ell : ℚ) (hn : 0 < n) (hp : 0 < p) (u : Fin n → ℤ) :
    Superlattice.superlattice B p u ≤ Grid.grid n (scheduledMesh B p ell) := by
  rw [scheduledMesh_eq_commonMesh]
  exact superlattice_le_commonGrid B p ell _ hn hp u

theorem scheduledMesh_alignment (B : RationalBasis n) (p : ℕ) (ell : ℚ)
    (hn : 0 < n) (hp : 0 < p) :
    (∃ k : ℤ, ell / (2 * scheduledMesh B p ell) = k) ∧
    ∀ j : Fin (Algorithm.depth n + 1),
      ∃ k : ℤ, Algorithm.rationalWidth n ell j / (6 * scheduledMesh B p ell) = k := by
  rw [scheduledMesh_eq_commonMesh]
  exact commonMesh_alignment B p ell _ hn hp

theorem scheduledMesh_div_scale_le (B : RationalBasis n) (p : ℕ) (ell : ℚ)
    (hn : 0 < n) (hp : 0 < p) (hell : 0 < ell) :
    scheduledMesh B p ell / ell ≤ 1 / (n : ℚ) ^ 10 := by
  rw [scheduledMesh_eq_commonMesh]
  exact commonMesh_div_scale_le B p ell _ hn hp hell

/-- An explicit polynomial in dimension, input encoding length, and `p.size`.
Both auxiliary bounds are T19's already proved polynomials. -/
def scheduledMeshEncodingBound (B : RationalBasis n) (p : ℕ) : ℕ :=
  2 * (p.size + size B + Algorithm.candidateEncodingBound B +
    (Algorithm.depthSearchBound n + 1) *
      (4 * n ^ 3 + 19 + 23 * Algorithm.depthSearchBound n +
        Algorithm.candidateEncodingBound B) + 10 * n) + 17

/-- Every candidate scale, including incorrect ones, has the same mesh encoding bound. -/
theorem scheduledMesh_candidate_encoding (B : RationalBasis n) (p : ℕ)
    (hn : 1 ≤ n) (hp : 0 < p) (ell : ℚ) (hell : ell ∈ Algorithm.scaleGrid B hn) :
    (encRat (scheduledMesh B p ell)).length ≤ scheduledMeshEncodingBound B p := by
  let R : Fin (Algorithm.depth n + 1) → ℚ :=
    fun j => Algorithm.rationalWidth n ell j
  let W := 4 * n ^ 3 + 19 + 23 * Algorithm.depthSearchBound n +
    Algorithm.candidateEncodingBound B
  have hwidth (j : Fin (Algorithm.depth n + 1)) : (encRat (R j)).length ≤ W := by
    have hj : (j : ℕ) ≤ Algorithm.computedDepth n := by
      rw [Algorithm.computedDepth_eq_depth]
      omega
    simpa only [R, W, Algorithm.depthSearchBound] using
      Algorithm.rationalWidth_candidate_encoding B hn ell hell j hj
  have hsum : (∑ j, (encRat (R j)).length) ≤ (Algorithm.depth n + 1) * W := by
    calc
      (∑ j, (encRat (R j)).length) ≤ ∑ _j : Fin (Algorithm.depth n + 1), W :=
        Finset.sum_le_sum fun j _ => hwidth j
      _ = (Algorithm.depth n + 1) * W := by simp
  have hdepth : Algorithm.depth n + 1 ≤ Algorithm.depthSearchBound n + 1 := by
    rw [← Algorithm.computedDepth_eq_depth]
    exact Nat.add_le_add_right (Algorithm.computedDepth_le_searchBound n) 1
  have hsum' := hsum.trans (Nat.mul_le_mul_right W hdepth)
  dsimp only [R] at hsum'
  have hscale : (encRat ell).length ≤ Algorithm.candidateEncodingBound B :=
    Algorithm.scaleGrid_encoding_polynomial B hn ell hell
  have hmesh := commonMesh_encRat_length_le_inputs B p ell R (by omega) hp
  dsimp only [R] at hmesh
  rw [← scheduledMesh_eq_commonMesh] at hmesh
  have hnsize : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  change (encRat (scheduledMesh B p ell)).length ≤
    2 * (p.size + size B + Algorithm.candidateEncodingBound B +
      (Algorithm.depthSearchBound n + 1) * W + 10 * n) + 17
  omega

/-- The explicit public denominator has the same uniform polynomial bit bound. -/
theorem scheduledMesh_candidate_denominator_size (B : RationalBasis n) (p : ℕ)
    (hn : 1 ≤ n) (hp : 0 < p) (ell : ℚ) (hell : ell ∈ Algorithm.scaleGrid B hn) :
    (meshDenominator B p ell
      (fun j : Fin (Algorithm.depth n + 1) => Algorithm.rationalWidth n ell j)).size ≤
        scheduledMeshEncodingBound B p := by
  have hlength := commonMesh_encRat_length B p ell
    (fun j : Fin (Algorithm.depth n + 1) => Algorithm.rationalWidth n ell j)
    (by omega) hp
  have hbound := scheduledMesh_candidate_encoding B p hn hp ell hell
  rw [scheduledMesh_eq_commonMesh, hlength] at hbound
  omega

end LinftySVP.Implementation
