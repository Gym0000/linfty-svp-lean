import LinftySVP.Lattice.Shortest
import LinftySVP.Geometry.LatticePacking
import LinftySVP.Analysis.BoxPeriodization
import LinftySVP.Geometry.GridMoments
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Box moments and the lattice theta bound

This module connects the separated-set estimate to the same rational column
lattice used by the finite-grid counts. The analytic corollaries below retain
the explicit standard periodization input.
-/

noncomputable section

open scoped BigOperators

namespace LinftySVP.Geometry

variable {n : ℕ}

/-- The mathematical reference law for finite shifts. This is not a sampling
program or a claim about the cost of enumerating the quotient. -/
abbrev boxUniformLaw (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  Grid.uniformPMF α

/-- Weighted PMF expectation is exactly the normalized finite sum. -/
theorem boxUniformLaw_expectation {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) :
    (∑ a, ((boxUniformLaw α) a).toReal * f a) =
      (∑ a, f a) / Fintype.card α :=
  Grid.uniformPMF_expectation α f

/-- The actual real-coordinate lattice is separated at its infinity minimum. -/
theorem realLattice_cubeSeparated (B : RationalBasis n) (hn : 1 ≤ n) :
    CubeSeparatedAt (shortestLength B) (realLattice B : Set (Fin n → ℝ)) := by
  intro x hx y hy hxy
  exact realLattice_coord_separation hn hx hy hxy

/-- Packing applied to the original lattice, with no external analysis input. -/
theorem realLattice_tent_le_nine_eighths (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) {R : ℝ} (hR : 8 * shortestLength B / 9 ≤ R) :
    (∑' w : realLattice B, ∏ i, tent R (w.1 i)) ≤
      (9 / 8 : ℝ) ^ n * R ^ (2 * n) / shortestLength B ^ n :=
  separated_tent_sum_le_nine_eighths (shortestLength_pos B hn hB) hR
    (realLattice_cubeSeparated B hn)

/-- Changing the indexing subtype does not change the tent mass. -/
theorem rational_tent_tsum_eq_real (B : RationalBasis n) (R : ℝ) :
    (∑' w : latticeSubgroup B, ∏ i, tent R (w.1 i : ℝ)) =
      ∑' w : realLattice B, ∏ i, tent R (w.1 i) := by
  exact Analysis.latticeTentMass_eq_real B R

theorem rationalLattice_tent_le_nine_eighths (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) {R : ℝ} (hR : 8 * shortestLength B / 9 ≤ R) :
    (∑' w : latticeSubgroup B, ∏ i, tent R (w.1 i : ℝ)) ≤
      (9 / 8 : ℝ) ^ n * R ^ (2 * n) / shortestLength B ^ n := by
  rw [rational_tent_tsum_eq_real]
  exact realLattice_tent_le_nine_eighths B hn hB hR

/-- Equation `cube-theta` for the original rational lattice. The only external
input is the explicitly named standard L6 periodization interface. -/
theorem cube_theta_le (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    {R : ℝ} (hR : 8 * shortestLength B / 9 ≤ R) :
    1 + Analysis.theta B R ≤
      (9 / 8 : ℝ) ^ n * covolume B / shortestLength B ^ n := by
  have hlam := shortestLength_pos B hn hB
  have hRpos : 0 < R := by nlinarith
  have hmass : Analysis.latticeTentMass B R ≤
      (9 / 8 : ℝ) ^ n * R ^ (2 * n) / shortestLength B ^ n :=
    rationalLattice_tent_le_nine_eighths B hn hB hR
  rw [Analysis.theta_tent_identity L6 B hB R hRpos]
  calc
    covolume B / R ^ (2 * n) * Analysis.latticeTentMass B R ≤
        covolume B / R ^ (2 * n) *
          ((9 / 8 : ℝ) ^ n * R ^ (2 * n) / shortestLength B ^ n) :=
      mul_le_mul_of_nonneg_left hmass
        (div_nonneg (covolume_nonneg B) (pow_nonneg hRpos.le _))
    _ = (9 / 8 : ℝ) ^ n * covolume B / shortestLength B ^ n := by
      field_simp

/-- The weighted expectation of the finite reference PMF is the same average
used in the exact counting proofs. -/
theorem boxUniformLaw_expectation_eq_finiteAverage {α : Type*}
    [Fintype α] [Nonempty α] (f : α → ℝ) :
    (∑ a, ((boxUniformLaw α) a).toReal * f a) = finiteAverage f :=
  boxUniformLaw_expectation f

/-- Lemma 4.5's second moment. The discrete correlation was proved without L6;
only this rewriting to the actual dual sinc series uses L6. -/
theorem finiteAverage_boxCount_sq_theta (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) {δ R : ℚ}
    (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (z : Fin n → ℚ)
    (m : ℕ) (hR : R = m * δ) (hRpos : 0 < R) :
    finiteAverage (fun a => (boxCount B δ z R a : ℝ) ^ 2) =
      (1 + Analysis.theta B R) * ((R : ℝ) ^ n / covolume B) ^ 2 := by
  rw [finiteAverage_boxCount_sq B hB hδ hgrid z m hR]
  change (1 / covolume B) * Analysis.latticeTentMass B R = _
  rw [Analysis.latticeTentMass_eq_theta L6 B hB R (by exact_mod_cast hRpos)]
  rw [show (R : ℝ) ^ (2 * n) = ((R : ℝ) ^ n) ^ 2 by ring_nf]
  ring

/-- Equal second moments give the mixed bound for any two midpoint shifts.
In fact `z` and `z'` may be arbitrary rational vectors. -/
theorem finiteAverage_boxCount_mul_le_theta (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) {δ R : ℚ}
    (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (z z' : Fin n → ℚ)
    (m : ℕ) (hR : R = m * δ) (hRpos : 0 < R) :
    finiteAverage (fun a => (boxCount B δ z R a : ℝ) * boxCount B δ z' R a) ≤
      (1 + Analysis.theta B R) * ((R : ℝ) ^ n / covolume B) ^ 2 :=
  finiteAverage_mul_le_of_second_moments _ _ _
    (finiteAverage_boxCount_sq_theta L6 B hB hδ hgrid z m hR hRpos)
    (finiteAverage_boxCount_sq_theta L6 B hB hδ hgrid z' m hR hRpos)

/-- The variance under the very same finite quotient law. -/
theorem finiteAverage_boxCount_variance (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) {δ R : ℚ}
    (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (z : Fin n → ℚ)
    (m : ℕ) (hR : R = m * δ) (hRpos : 0 < R) :
    finiteAverage (fun a => ((boxCount B δ z R a : ℝ) -
      (R : ℝ) ^ n / covolume B) ^ 2) =
      Analysis.theta B R * ((R : ℝ) ^ n / covolume B) ^ 2 := by
  rw [finiteAverage_centered_sq _ _
    (finiteAverage_boxCount B hB hδ hgrid z m hR),
    finiteAverage_boxCount_sq_theta L6 B hB hδ hgrid z m hR hRpos]
  ring

theorem pmf_boxCount_variance (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) {δ R : ℚ}
    (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (z : Fin n → ℚ)
    (m : ℕ) (hR : R = m * δ) (hRpos : 0 < R) :
    (∑ a, ((boxUniformLaw (Grid.GridQuotient B δ)) a).toReal *
      ((boxCount B δ z R a : ℝ) - (R : ℝ) ^ n / covolume B) ^ 2) =
      Analysis.theta B R * ((R : ℝ) ^ n / covolume B) ^ 2 := by
  rw [boxUniformLaw_expectation_eq_finiteAverage]
  exact finiteAverage_boxCount_variance L6 B hB hδ hgrid z m hR hRpos

/-- The ideal shift law with finiteness proved internally from the input data. -/
def gridShiftLaw (B : RationalBasis n) (hB : B.det ≠ 0) (δ : ℚ) (hδ : 0 < δ)
    (hgrid : latticeSubgroup B ≤ Grid.grid n δ) : PMF (Grid.GridQuotient B δ) :=
  let := Grid.finite_gridQuotient B hB δ hδ hgrid
  letI := Fintype.ofFinite (Grid.GridQuotient B δ)
  boxUniformLaw _

end LinftySVP.Geometry
