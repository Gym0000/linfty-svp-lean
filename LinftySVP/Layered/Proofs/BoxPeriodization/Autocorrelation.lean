import LinftySVP.Layered.Proofs.BoxPeriodization.Basic

/-! # The second moment in physical coordinates

Unfolding one factor in the square leaves an integral of the count on the
box. Each displacement then contributes the exact product of overlap lengths.
-/

noncomputable section

namespace LinftySVP.Layered.Proofs.BoxPeriodization

open MeasureTheory Analysis

variable {n : ℕ}

theorem overlap_integral (R : ℝ) (w : Fin n → ℝ) :
    (∫ x in realMidpointBox R, chi R (w + x)) = ∏ i, Geometry.tent R (w i) := by
  classical
  let a (i : Fin n) := max (-(R / 2)) (-(R / 2) - w i)
  let b (i : Fin n) := min (R / 2) (R / 2 - w i)
  let S := Set.univ.pi fun i => Set.Ico (a i) (b i)
  have hm (x : Fin n → ℝ) : x ∈ S ↔ x ∈ realMidpointBox R ∧ w + x ∈ realMidpointBox R := by
    simp only [S, Set.mem_univ_pi, Set.mem_Ico, a, b, max_le_iff, lt_min_iff,
      realMidpointBox, Set.mem_ofPred_eq, Pi.add_apply]
    constructor
    · intro h
      exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩,
        fun i => ⟨by linarith [(h i).1.2], by linarith [(h i).2.2]⟩⟩
    · rintro ⟨h, h'⟩ i
      exact ⟨⟨(h i).1, by linarith [(h' i).1]⟩, ⟨(h i).2, by linarith [(h' i).2]⟩⟩
  have he : (realMidpointBox R).indicator (fun x => chi R (w + x)) =
      S.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ realMidpointBox R <;> by_cases hw : w + x ∈ realMidpointBox R <;>
      simp [chi, Set.indicator, hm, hx, hw]
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [← integral_indicator (measurableSet_box R), he, integral_indicator hS, setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def]
  dsimp only [S]
  rw [Real.volume_pi_Ico, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [ENNReal.toReal_ofReal', Geometry.tent]
  congr 1
  by_cases h : 0 ≤ w i
  · rw [abs_of_nonneg h]
    dsimp [a, b]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos (le_of_not_ge h)]
    dsimp [a, b]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring

theorem unfold_square (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) :
    (∫ x in boxFundamentalDomain B hB, boxPeriodization B R x ^ 2) =
      ∫ x in realMidpointBox R, boxPeriodization B R x := by
  classical
  let f := (realMidpointBox R).indicator (boxPeriodization B R)
  let : IsFiniteMeasure (volume.restrict (realMidpointBox (n := n) R)) :=
    isFiniteMeasure_restrict.mpr (bounded_box R).measure_lt_top.ne
  have hJ : IntegrableOn (boxPeriodization B R) (realMidpointBox R) :=
    (periodization_memLp B hB R 1 _).integrable le_rfl
  have hf : Integrable f := hJ.integrable_indicator (measurableSet_box R)
  have hsum (x : Fin n → ℝ) :
      (∑' w : realLattice B, f (w.val + x)) = boxPeriodization B R x ^ 2 := by
    have hterm (w : realLattice B) : f (w.val + x) = chi R (w.val + x) * boxPeriodization B R x := by
      by_cases h : w.val + x ∈ realMidpointBox R <;> simp [f, chi, h, periodization_add]
    simp_rw [hterm, tsum_mul_right, ← periodization_eq, pow_two]
  simp_rw [← hsum]
  exact (unfold_integral B hB hf).trans (integral_indicator (measurableSet_box R))

theorem autocorrelation (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) :
    HasSum (fun w : lattice B => ∏ i, Geometry.tent R (realEmbedding w.1 i))
      (covolume B * ∫ x, boxPeriodization B R x ^ 2 ∂boxFundamentalMeasure B hB) := by
  classical
  let : Countable (realLattice B) := (latticeRealEquiv B).symm.injective.countable
  let S := realMidpointBox (n := n) R
  let F (w : realLattice B) (x : Fin n → ℝ) := chi R (w.1 + x)
  have hi (w : realLattice B) : IntegrableOn (F w) S :=
    ((integrable_chi R).comp_add_left w.val).integrableOn
  have hs : Summable (fun w : realLattice B => ∫ x in S, ‖F w x‖) := by
    apply summable_of_hasFiniteSupport
    apply (finite_active B hB R (bounded_box R)).subset
    intro w hw
    by_contra hn
    apply hw
    calc
      _ = ∫ _x in S, (0 : ℝ) := by
        refine setIntegral_congr_fun (measurableSet_box R) fun x hx => ?_
        have h : w.val + x ∉ realMidpointBox R := fun hm => hn ⟨x, hx, hm⟩
        simp [F, chi, h]
      _ = 0 := by simp
  rw [fundamental_integral, ← mul_assoc, mul_inv_cancel₀ (covolume_pos hB).ne', one_mul,
    unfold_square B hB R]
  have h := hasSum_integral_of_summable_integral_norm (F := F) hi hs
  simp only [F, S, overlap_integral, ← periodization_eq] at h
  exact (latticeRealEquiv B).hasSum_iff.mpr h

end LinftySVP.Layered.Proofs.BoxPeriodization
