import LinftySVP.Lattice.Basic

/-!
# Attainment of the exact infinity minimum

After clearing the input matrix denominator, every lattice infinity norm is a
natural number divided by that fixed positive denominator. Natural well ordering
therefore gives an attained minimum. This is mathematical existence only; no
oracle, enumeration algorithm or running-time bound is asserted.
-/

noncomputable section

namespace LinftySVP

variable {n : ℕ}

theorem infNorm_pos_iff (v : Fin n → ℚ) : 0 < infNorm v ↔ v ≠ 0 :=
  norm_pos_iff

/-- The maximum coordinate is attained in positive dimension. -/
theorem exists_abs_coord_eq_infNorm (hn : 1 ≤ n) (v : Fin n → ℚ) :
    ∃ i, |(v i : ℝ)| = infNorm v := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := (IsGreatest.pi_norm v).1
  refine ⟨i, ?_⟩
  simpa only [← Rat.norm_cast_real, Real.norm_eq_abs, infNorm] using hi

/-- Clearing the single matrix denominator clears every lattice vector. -/
theorem den_smul_latticeMap (B : RationalBasis n) (z : Fin n → ℤ) :
    (B.den : ℚ) • latticeMap B z = fun i => (B.num.mulVec z i : ℚ) := by
  ext i
  change (B.den : ℚ) * (∑ j, B i j * (z j : ℚ)) = _
  rw [Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  have he := (div_eq_iff (Nat.cast_ne_zero.mpr B.den_ne_zero)).mp (B.num_div_den i j)
  change (B.den : ℚ) * (B i j * (z j : ℚ)) = _
  rw [← mul_assoc, show (B.den : ℚ) * B i j = (B.num i j : ℚ) by
    simpa [mul_comm] using he.symm]

/-- Infinity lengths, multiplied by a common positive denominator, are natural.
This is a discrete length certificate, rather than a Euclidean squared length. -/
theorem cleared_infNorm (B : RationalBasis n) (hn : 1 ≤ n) (z : Fin n → ℤ) :
    ∃ N : ℕ, (N : ℝ) = (B.den : ℝ) * infNorm (latticeMap B z) := by
  let u := B.num.mulVec z
  obtain ⟨i, hi⟩ := exists_abs_coord_eq_infNorm hn (fun j => (u j : ℚ))
  refine ⟨(u i).natAbs, ?_⟩
  have hnat : ((u i).natAbs : ℝ) = |(u i : ℝ)| := by
    calc
      ((u i).natAbs : ℝ) = (((u i).natAbs : ℤ) : ℝ) := by simp
      _ = |(u i : ℝ)| := by rw [Int.natCast_natAbs, Int.cast_abs]
  rw [hnat]
  have hnorm : infNorm ((B.den : ℚ) • latticeMap B z) =
      (B.den : ℝ) * infNorm (latticeMap B z) := by
    change ‖(B.den : ℚ) • latticeMap B z‖ = (B.den : ℝ) * ‖latticeMap B z‖
    rw [norm_smul]
    congr 1
    rw [← Rat.norm_cast_real]
    simp
  rw [← hnorm, den_smul_latticeMap]
  simpa only [Rat.cast_intCast] using hi

theorem latticeMap_injective {B : RationalBasis n} (hB : B.det ≠ 0) :
    Function.Injective (latticeMap B) := by
  intro z w h
  funext i
  exact_mod_cast congrFun (Matrix.mulVec_injective_of_det_ne_zero hB h) i

/-- A positive-dimensional nonsingular rational lattice has a nonzero point. -/
theorem exists_ne_zero_mem_lattice (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) : ∃ v ∈ lattice B, v ≠ 0 := by
  let j : Fin n := ⟨0, by omega⟩
  let z : Fin n → ℤ := Pi.single j 1
  refine ⟨latticeMap B z, ⟨z, rfl⟩, ?_⟩
  intro h
  have := congrFun (latticeMap_injective hB (h.trans (map_zero (latticeMap B)).symm)) j
  simp [z] at this

/-- Attainment uses only positive dimension and a nonsingular rational basis. -/
theorem exists_isShortestInfinity (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) : ∃ v, IsShortestInfinity B v := by
  classical
  let P : ℕ → Prop := fun N => ∃ v ∈ lattice B, v ≠ 0 ∧
    (N : ℝ) = (B.den : ℝ) * infNorm v
  have hex : ∃ N, P N := by
    obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_lattice B hn hB
    obtain ⟨z, rfl⟩ := (mem_lattice_iff B v).mp hv
    obtain ⟨N, hN⟩ := cleared_infNorm B hn z
    exact ⟨N, _, ⟨z, rfl⟩, hv0, hN⟩
  obtain ⟨v, hv, hv0, hN⟩ := Nat.find_spec hex
  refine ⟨v, hv, hv0, ?_⟩
  intro u hu hu0
  obtain ⟨z, rfl⟩ := (mem_lattice_iff B u).mp hu
  obtain ⟨N, hN'⟩ := cleared_infNorm B hn z
  have hle : Nat.find hex ≤ N := Nat.find_min' hex ⟨_, ⟨z, rfl⟩, hu0, hN'⟩
  have hleR : (Nat.find hex : ℝ) ≤ N := by exact_mod_cast hle
  rw [hN, hN'] at hleR
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < B.den by
    exact_mod_cast Nat.pos_of_ne_zero B.den_ne_zero)).mp hleR

/-- The infinity minimum uses exactly the existing `IsShortestInfinity` lengths.
Its positivity and attainment theorems explicitly require positive dimension. -/
def shortestLength (B : RationalBasis n) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ lattice B, v ≠ 0 ∧ r = infNorm v}

theorem shortestLength_nonneg (B : RationalBasis n) : 0 ≤ shortestLength B := by
  apply Real.sInf_nonneg
  rintro r ⟨v, _, _, rfl⟩
  exact infNorm_nonneg v

theorem shortestLength_le_infNorm {B : RationalBasis n} {v : Fin n → ℚ}
    (hv : v ∈ lattice B) (hv0 : v ≠ 0) : shortestLength B ≤ infNorm v := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨w, _, _, rfl⟩
    exact infNorm_nonneg w
  · exact ⟨v, hv, hv0, rfl⟩

theorem IsShortestInfinity.infNorm_eq_shortestLength {B : RationalBasis n}
    {v : Fin n → ℚ} (hv : IsShortestInfinity B v) : infNorm v = shortestLength B := by
  apply le_antisymm
  · change infNorm v ≤ sInf {r : ℝ | ∃ w ∈ lattice B, w ≠ 0 ∧ r = infNorm w}
    apply le_csInf (s := {r : ℝ | ∃ w ∈ lattice B, w ≠ 0 ∧ r = infNorm w})
      ⟨infNorm v, v, hv.1, hv.2.1, rfl⟩
    rintro r ⟨w, hw, hw0, rfl⟩
    exact hv.2.2 w hw hw0
  · exact shortestLength_le_infNorm hv.1 hv.2.1

theorem isShortestInfinity_iff {B : RationalBasis n} {v : Fin n → ℚ} :
    IsShortestInfinity B v ↔
      v ∈ lattice B ∧ v ≠ 0 ∧ infNorm v = shortestLength B := by
  constructor
  · intro hv
    exact ⟨hv.1, hv.2.1, hv.infNorm_eq_shortestLength⟩
  · rintro ⟨hv, hv0, hnorm⟩
    refine ⟨hv, hv0, ?_⟩
    intro w hw hw0
    rw [hnorm]
    exact shortestLength_le_infNorm hw hw0

theorem shortestLength_attained (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) :
    ∃ v ∈ lattice B, v ≠ 0 ∧ infNorm v = shortestLength B := by
  obtain ⟨v, hv⟩ := exists_isShortestInfinity B hn hB
  exact ⟨v, (isShortestInfinity_iff.mp hv)⟩

theorem shortestLength_pos (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) : 0 < shortestLength B := by
  obtain ⟨v, _, hv0, hnorm⟩ := shortestLength_attained B hn hB
  rw [← hnorm]
  exact (infNorm_pos_iff v).mpr hv0

theorem shortestLength_le_infNorm_sub {B : RationalBasis n} {v w : Fin n → ℚ}
    (hv : v ∈ lattice B) (hw : w ∈ lattice B) (hvw : v ≠ w) :
    shortestLength B ≤ infNorm (v - w) := by
  exact shortestLength_le_infNorm (sub_mem_lattice hv hw) (sub_ne_zero.mpr hvw)

/-- Distinct lattice points differ by at least the infinity minimum in a coordinate. -/
theorem exists_coord_sub_ge_shortestLength {B : RationalBasis n} (hn : 1 ≤ n)
    {v w : Fin n → ℚ} (hv : v ∈ lattice B) (hw : w ∈ lattice B) (hvw : v ≠ w) :
    ∃ i, shortestLength B ≤ |(v i : ℝ) - (w i : ℝ)| := by
  obtain ⟨i, hi⟩ := exists_abs_coord_eq_infNorm hn (v - w)
  refine ⟨i, ?_⟩
  have h := shortestLength_le_infNorm_sub hv hw hvw
  simpa only [Pi.sub_apply, Rat.cast_sub] using h.trans_eq hi.symm

/-- Separation stated directly for the real submodule used by analysis. -/
theorem realLattice_coord_separation {B : RationalBasis n} (hn : 1 ≤ n)
    {x y : Fin n → ℝ} (hx : x ∈ realLattice B) (hy : y ∈ realLattice B) (hxy : x ≠ y) :
    ∃ i, shortestLength B ≤ |x i - y i| := by
  obtain ⟨v, hv, rfl⟩ := (mem_realLattice_iff B x).mp hx
  obtain ⟨w, hw, rfl⟩ := (mem_realLattice_iff B y).mp hy
  exact exists_coord_sub_ge_shortestLength hn hv hw (fun h => hxy (congrArg realEmbedding h))

end LinftySVP
