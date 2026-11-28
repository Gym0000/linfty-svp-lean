import LinftySVP.Layered.Proofs.C14.Box

/-! Global minimality of the concrete finite search and its installation
at the cutoff literal of any frozen image. -/

namespace LinftySVP.Layered.Main.C14

open C5 Algorithm Model FasterSVP.GDD26 FasterSVP.GDD26.A4Math

private theorem score_pos_iff {n} (A : Mat n n) (c : Code n) :
    0 < (sample A c).score ↔ (sample A c).point ≠ 0 := by
  rw [← Rat.cast_pos (K := ℝ), score_real]
  exact norm_pos_iff

private theorem score_le_iff {n} (A : Mat n n) (a b : Code n) :
    (sample A a).score ≤ (sample A b).score ↔
      infNorm (sample A a).point ≤ infNorm (sample A b).point := by
  rw [← Rat.cast_le (K := ℝ), score_real, score_real]

/-- The same run used by the cost field returns a shortest nonzero lattice
vector. Only correctness requires the validity proof. -/
theorem runSmall_correct {n} (B : RationalBasis n) (valid : ValidInput B) :
    IsShortestInfinity B (runSmall B).out := by
  let A := applyChange B (lll B).out
  let win := (scan A (count n) le_rfl (seed n)).out
  have rank : FullColRank B := Matrix.linearIndependent_cols_of_det_ne_zero valid.2
  have rankA : FullColRank A := fullColRank_mul_intMatrix B rank _ (lll_unit B)
  have same : FasterSVP.GDD26.lattice A = FasterSVP.GDD26.lattice B :=
    sameLattice_mul_intMatrix B _ (lll_unit B)
  have seedpos : 0 < (sample A (seed n)).score := (score_pos_iff A _).mpr (by
    rw [seed_point A valid.1]
    exact rankA.ne_zero _)
  obtain ⟨positive, first, all⟩ := scan_min A (count n) le_rfl (seed n) seedpos
  rw [runSmall_point]
  change IsShortestInfinity B (sample A win).point
  refine ⟨?_,(score_pos_iff A win).mp positive,?_⟩
  · change (sample A win).point ∈ FasterSVP.GDD26.lattice B
    rw [← same, sample_point]
    exact ⟨digits win,rfl⟩
  intro v memv nz
  by_cases small : infNorm v ≤ infNorm (col A ⟨0,valid.1⟩)
  · have inA : v ∈ FasterSVP.GDD26.lattice A := same.symm ▸ memv
    obtain ⟨z,hz⟩ := inA
    change position A z = v at hz
    have inside : infNorm (position A z) ≤ infNorm (col A ⟨0,valid.1⟩) := by
      rw [hz]
      exact small
    obtain ⟨c, code⟩ := digits_cover z (bounded_coefficients B valid.1 rank z inside)
    have point : (sample A c).point = v := by rw [sample_point,code,hz]
    rw [← point]
    exact (score_le_iff A win c).mp (all c c.isLt ((score_pos_iff A c).mpr (by rwa [point])))
  · have h := (score_le_iff A win (seed n)).mp first
    rw [seed_point A valid.1] at h
    exact h.trans (le_of_not_ge small)

/-- The value projection is executable. The validity and cutoff arguments
give the dependent return type demanded by the image. -/
def smallSolver (N : ℕ) : SmallSolution N where
  select B valid _ := ⟨(runSmall B).out,(runSmall_correct B valid).1,
    (runSmall_correct B valid).2.1⟩
  cost B := (runSmall B).work

def withSmall (other : Image) : Image :=
  {other with smallSolver := smallSolver other.cutoff.value}

/-- The frozen field of the image with C14 installed. -/
theorem smallCorrect (other : Image) : SmallSpec (withSmall other).smallSolver := by
  intro n B valid _
  exact runSmall_correct B valid

end LinftySVP.Layered.Main.C14
