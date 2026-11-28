import LinftySVP.Superlattice.ForcedTerm
import LinftySVP.Geometry.BoxMoments
import LinftySVP.Superlattice.KernelAverage

/-! # Low-variance good events for fixed width families

The probability lemmas work with an arbitrary finite distribution given by its
nonnegative real weights.  Thus they apply to the nonzero finite-field sampler
of T07 without an independence assumption between the width events.  A family
`Θ : ι → Ω → ℝ` is fixed before the sample `ω`; an adaptively selected family is
not covered by the expectation premise.

The final theorem uses T03's actual sinc series through T07's sampled dual
mass.  Its expectation bound and forced term are instantiated internally.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace LinftySVP.Superlattice.GoodEvent

/-- Finite weighted Markov inequality, including all atoms on the threshold. -/
theorem markov {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hX : ∀ ω, 0 ≤ X ω)
    {a : ℝ} (ha : 0 < a) :
    (∑ ω, if a ≤ X ω then w ω else 0) ≤ (∑ ω, w ω * X ω) / a := by
  classical
  apply (le_div_iff₀ ha).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  split_ifs with hω
  · exact mul_le_mul_of_nonneg_left hω (hw ω)
  · simpa only [zero_mul] using mul_nonneg (hw ω) (hX ω)

/-- A union bound for a predetermined finite family of nonnegative variables.
The estimate uses only the per-width expectation bounds, not independence. -/
theorem fixed_family_bad_probability {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (Θ : ι → Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hΘ : ∀ i ω, 0 ≤ Θ i ω)
    {a E : ℝ} (ha : 0 < a)
    (hmean : ∀ i, (∑ ω, w ω * Θ i ω) ≤ E) :
    (∑ ω, if ∃ i, a ≤ Θ i ω then w ω else 0) ≤
      (Fintype.card ι : ℝ) * (E / a) := by
  classical
  calc
    (∑ ω, if ∃ i, a ≤ Θ i ω then w ω else 0) ≤
        ∑ ω, ∑ i, if a ≤ Θ i ω then w ω else 0 := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases hh : ∃ i, a ≤ Θ i ω
      · obtain ⟨i, hi⟩ := hh
        rw [ite_eq_left (show ∃ i, a ≤ Θ i ω from ⟨i, hi⟩)]
        have hnonneg (j : ι) (_ : j ∈ (Finset.univ : Finset ι)) :
            0 ≤ if a ≤ Θ j ω then w ω else 0 := by
          split_ifs
          · exact hw ω
          · exact le_rfl
        exact (by simpa only [ite_eq_left hi] using
          (Finset.single_le_sum (f := fun i => if a ≤ Θ i ω then w ω else 0)
            hnonneg (Finset.mem_univ i)))
      · simp only [ite_eq_right hh]
        apply Finset.sum_nonneg
        intro i _
        split_ifs
        · exact hw ω
        · exact le_rfl
    _ = ∑ i, ∑ ω, if a ≤ Θ i ω then w ω else 0 := Finset.sum_comm
    _ ≤ ∑ i : ι, E / a := by
      apply Finset.sum_le_sum
      intro i _
      exact (markov w (Θ i) hw (hΘ i) ha).trans
        (div_le_div_of_nonneg_right (hmean i) ha.le)
    _ = _ := by simp

/-- The dyadic form used by the random-superlattice argument.  Widths are
indexed before sampling, and each expectation is at most `2^(1-4h)`.
The bad probability is at most `m * 2^(1-3h)`.  Inverses of natural powers avoid
natural subtraction in negative exponents. -/
theorem fixed_widths_bad_probability {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (Θ : ι → Ω → ℝ) (h : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hΘ : ∀ i ω, 0 ≤ Θ i ω)
    (hmean : ∀ i, (∑ ω, w ω * Θ i ω) ≤ 2 / (2 : ℝ) ^ (4 * h)) :
    (∑ ω, if ∃ i, 1 / (2 : ℝ) ^ h ≤ Θ i ω then w ω else 0) ≤
      (Fintype.card ι : ℝ) * (2 / (2 : ℝ) ^ (3 * h)) := by
  have hh := fixed_family_bad_probability w Θ hw hΘ
    (by positivity : 0 < 1 / (2 : ℝ) ^ h) hmean
  have heq : (2 / (2 : ℝ) ^ (4 * h)) / (1 / (2 : ℝ) ^ h) =
      2 / (2 : ℝ) ^ (3 * h) := by
    have hpow : (2 : ℝ) ^ (4 * h) = (2 : ℝ) ^ (3 * h) * (2 : ℝ) ^ h := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    field_simp
  rwa [heq] at hh

/-- Exact finite-sum bridge for the probability of an event under an actual
PMF.  No measurability convention or auxiliary probability definition is needed. -/
theorem pmf_event_probability {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (s : Set Ω) :
    (μ.toOuterMeasure s).toReal = ∑ ω, if ω ∈ s then (μ ω).toReal else 0 := by
  classical
  rw [μ.toOuterMeasure_apply_fintype]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]
  · intro ω _
    by_cases hω : ω ∈ s <;> simp [Set.indicator, hω, μ.apply_ne_top]

/-- The fixed-width conclusion for an actual finite PMF, with its event
probability explicitly connected to the weighted finite theorem. -/
theorem pmf_fixed_widths_bad_probability {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : PMF Ω) (Θ : ι → Ω → ℝ) (h : ℕ)
    (hΘ : ∀ i ω, 0 ≤ Θ i ω)
    (hmean : ∀ i, (∑ ω, (μ ω).toReal * Θ i ω) ≤ 2 / (2 : ℝ) ^ (4 * h)) :
    (μ.toOuterMeasure {ω | ∃ i, 1 / (2 : ℝ) ^ h ≤ Θ i ω}).toReal ≤
      (Fintype.card ι : ℝ) * (2 / (2 : ℝ) ^ (3 * h)) := by
  rw [pmf_event_probability]
  refine le_trans (le_of_eq ?_) (fixed_widths_bad_probability
    (fun ω => (μ ω).toReal) Θ h (fun ω => ENNReal.toReal_nonneg) hΘ hmean)
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact False.elim (h₂ h₁)
  · exact False.elim (h₁ h₂)
  · rfl

/-- The unforced part is small from the actual `9/8` theta theorem and the
chosen prime lower bound, at every width in the packing range. -/
theorem theta_div_prime_le (L6 : Literature.BoxPeriodization)
    {n p h : ℕ} (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    {ell R : ℝ} (hell : 0 < ell) (hscale : ell ≤ shortestLength B)
    (hR : 8 * shortestLength B / 9 ≤ R) (hp : 0 < p)
    (hprime : (9 / 8 : ℝ) ^ n * covolume B / ell ^ n * (2 : ℝ) ^ (4 * h) ≤ p) :
    (p : ℝ)⁻¹ * Analysis.theta B R ≤ 1 / (2 : ℝ) ^ (4 * h) := by
  have ht := Geometry.cube_theta_le L6 B hn hB hR
  have hbound : Analysis.theta B R ≤ (9 / 8 : ℝ) ^ n * covolume B / ell ^ n := by
    apply le_trans (by linarith : Analysis.theta B R ≤
      (9 / 8 : ℝ) ^ n * covolume B / shortestLength B ^ n)
    exact div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (covolume_nonneg B)) (pow_pos hell _)
      (pow_le_pow_left₀ hell.le hscale _)
  calc
    _ ≤ (p : ℝ)⁻¹ * ((9 / 8 : ℝ) ^ n * covolume B / ell ^ n) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((9 / 8 : ℝ) ^ n / ell ^ n) * (covolume B / p) := by ring
    _ ≤ ((9 / 8 : ℝ) ^ n / ell ^ n) *
        (ell ^ n * (8 / 9 : ℝ) ^ n / (2 : ℝ) ^ (4 * h)) :=
      mul_le_mul_of_nonneg_left (ForcedTerm.covolume_div_prime_le B hell hp hprime) (by positivity)
    _ = _ := by
      have he : (9 / 8 : ℝ) ^ n * (8 / 9 : ℝ) ^ n = 1 := by
        rw [← mul_pow]
        norm_num
      field_simp [hell.ne']
      rw [he]

/-- A finite sum over all samples with zero weight at the forbidden zero vector
is the exact normalized sum over the nonzero sample space. -/
theorem nonzero_weighted_sum {Ω : Type*} [Fintype Ω] [Zero Ω] [DecidableEq Ω]
    (c : ℝ) (f : Ω → ℝ) :
    (∑ u, (if u = 0 then 0 else c) * f u) = c * ∑ u ∈ Finset.univ.erase 0, f u := by
  classical
  rw [Finset.mul_sum]
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset Ω))
    (f := fun u => (if u = 0 then 0 else c) * f u) (Finset.mem_univ 0)
  simp only [ite_true, zero_mul, add_zero] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro u hu
  rw [ite_eq_right (Finset.mem_erase.mp hu).1]

/-- A notation adapter for the actual sampled dual sinc series already used
by T07.  It introduces neither a new lattice nor an alternative Θ definition. -/
abbrev sampledTheta {n : ℕ} (B : RationalBasis n) (p : ℕ) (R : ℝ)
    (u : GFH26a.V n p) : ℝ :=
  (nonzeroMass (fun y => ENNReal.ofReal
    (Analysis.sincWeight R ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) y)))
    (GFH26a.EuclideanDual.dual (euclideanSuperlattice B p (sampleLift u)))).toReal

theorem sampledTheta_nonneg {n : ℕ} (B : RationalBasis n) (p : ℕ) (R : ℝ)
    (u : GFH26a.V n p) : 0 ≤ sampledTheta B p R u := ENNReal.toReal_nonneg

theorem sampledTheta_weighted_mean_le (L6 : Literature.BoxPeriodization)
    {n p h : ℕ} [Fact p.Prime] (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    {ell R : ℝ} (hell : 0 < ell) (hscale : ell ≤ shortestLength B)
    (hR : 8 * shortestLength B / 9 ≤ R) (hRpos : 0 < R)
    (hprime : (9 / 8 : ℝ) ^ n * covolume B / ell ^ n * (2 : ℝ) ^ (4 * h) ≤ p)
    (hforced : Analysis.theta B ((p : ℝ) * R) ≤ 1 / (2 : ℝ) ^ (4 * h)) :
    (∑ u : GFH26a.V n p,
      (if u = 0 then 0 else 1 / ((p ^ n - 1 : ℕ) : ℝ)) * sampledTheta B p R u) ≤
      2 / (2 : ℝ) ^ (4 * h) := by
  rw [nonzero_weighted_sum]
  have hW : nonzeroMass (fun y => ENNReal.ofReal
      (Analysis.sincWeight R ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) y)))
      (GFH26a.EuclideanDual.dual (euclideanLattice B)) ≠ ⊤ := by
    rw [nonzeroMass_sinc_eq_thetaENNReal B hB]
    exact Analysis.thetaENNReal_ne_top L6 B hB R hRpos
  rw [← expectedDualMass_toReal B hB _ hW]
  have hm := expected_sinc_mass_le_real (p := p) L6 hn B hB R hRpos
  have hr := theta_div_prime_le L6 B hn hB hell hscale hR
    (Fact.out : p.Prime).pos hprime
  exact (hm.trans (add_le_add hr hforced)).trans_eq (by ring)

end LinftySVP.Superlattice.GoodEvent
