import LinftySVP.Literature.BoxPeriodization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Group.Pointwise

/-! # Box counts on the half-open lattice cell

A bounded family of translates meets the box in a common finite set of lattice
points. Translating into the basis cell therefore bounds the count everywhere.
-/

noncomputable section

namespace LinftySVP.Layered.Proofs.BoxPeriodization

open MeasureTheory Analysis
open scoped Pointwise

variable {n : ℕ}

theorem midpointBox_eq_pi (R : ℝ) :
    realMidpointBox (n := n) R = Set.univ.pi (fun _ => Set.Ico (-(R / 2)) (R / 2)) := by
  ext x
  simp [realMidpointBox, Set.mem_pi, Set.mem_Ico]

theorem measurableSet_box (R : ℝ) : MeasurableSet (realMidpointBox (n := n) R) :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ico)

theorem bounded_box (R : ℝ) : Bornology.IsBounded (realMidpointBox (n := n) R) := by
  rw [midpointBox_eq_pi]
  exact Bornology.IsBounded.pi fun _ => (Metric.isBounded_Icc _ _).subset Set.Ico_subset_Icc_self

theorem volume_box (R : ℝ) (hR : 0 ≤ R) :
    (volume (realMidpointBox (n := n) R)).toReal = R ^ n := by
  rw [midpointBox_eq_pi, Real.volume_pi_Ico_toReal (fun _ => by dsimp; linarith)]
  simp [show R / 2 - -(R / 2) = R by ring]

/-- The physical-space real indicator. -/
def chi (R : ℝ) : (Fin n → ℝ) → ℝ := (realMidpointBox R).indicator (fun _ => 1)

theorem integrable_chi (R : ℝ) : Integrable (chi (n := n) R) :=
  (integrableOn_const (bounded_box R).measure_lt_top.ne).integrable_indicator (measurableSet_box R)

theorem periodization_eq (B : RationalBasis n) (R : ℝ) (t : Fin n → ℝ) :
    boxPeriodization B R t = ∑' w : realLattice B, chi R (w.1 + t) := by
  classical
  rw [← (latticeRealEquiv B).tsum_eq (fun w => chi R (w.1 + t))]
  unfold boxPeriodization
  apply tsum_congr
  intro w
  simp [chi, Set.indicator, add_comm]

theorem measurable_periodization (B : RationalBasis n) (R : ℝ) :
    Measurable (boxPeriodization B R) := by
  classical
  unfold boxPeriodization
  refine Measurable.tsum fun w => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_box R).preimage (measurable_add_const (realEmbedding w.val))

theorem periodization_add (B : RationalBasis n) (R : ℝ) (v : realLattice B) (x : Fin n → ℝ) :
    boxPeriodization B R (v.1 + x) = boxPeriodization B R x := by
  simp only [periodization_eq]
  exact (by simpa only [Equiv.coe_addRight, Submodule.coe_add, add_assoc] using
    (Equiv.addRight v).tsum_eq (fun w : realLattice B => chi R (w.1 + x)))

/-- The lattice points which can contribute anywhere in a bounded set of shifts. -/
theorem finite_active (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ)
    {K : Set (Fin n → ℝ)} (hK : Bornology.IsBounded K) :
    {w : realLattice B | ∃ x ∈ K, w.1 + x ∈ realMidpointBox R}.Finite := by
  let : Fact (B.det ≠ 0) := ⟨hB⟩
  let L := (realLattice B).toAddSubgroup
  let : DiscreteTopology L := inferInstanceAs (DiscreteTopology (realLattice B))
  have hf : ((realMidpointBox R - K) ∩ (L : Set (Fin n → ℝ))).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      ((bounded_box R).sub hK) L.isClosed_of_discreteTopology
  apply (hf.preimage (Subtype.val_injective (p := fun x => x ∈ realLattice B)).injOn).subset
  rintro w ⟨x, hx, hw⟩
  exact ⟨⟨w.1 + x, hw, x, hx, add_sub_cancel_right _ _⟩, w.2⟩

theorem finite_support (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (t : Fin n → ℝ) :
    {w : lattice B | t + realEmbedding w.1 ∈ realMidpointBox R}.Finite := by
  have hf := (finite_active B hB R (K := {t}) (Bornology.isBounded_singleton)).preimage
    (latticeRealEquiv B).injective.injOn
  exact hf.subset fun w hw => ⟨t, rfl, by simpa only [Set.mem_ofPred_eq, latticeRealEquiv_apply, add_comm] using hw⟩

theorem periodization_bounded (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) :
    ∃ C : ℝ, ∀ t, ‖boxPeriodization B R t‖ ≤ C := by
  classical
  let D := boxFundamentalDomain B hB
  let S := (finite_active B hB R (K := D) (ZSpan.fundamentalDomain_isBounded _)).toFinset
  refine ⟨S.card, fun t => ?_⟩
  obtain ⟨v, hv, _⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (realVectorBasis B hB) t
  let w : realLattice B := ⟨v.1, (realLattice_eq_span_basis B hB).symm ▸ v.2⟩
  let x := w.1 + t
  rw [← periodization_add B R w t, periodization_eq]
  change ‖∑' u : realLattice B, chi R (u.1 + x)‖ ≤ _
  rw [tsum_eq_sum (s := S) (fun u hu => ?_)]
  · calc
      _ ≤ ∑ u ∈ S, ‖chi R (u.1 + x)‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ S, (1 : ℝ) := by
        gcongr with u
        by_cases h : u.1 + x ∈ realMidpointBox R <;> simp [chi, h]
      _ = _ := by simp
  · apply Set.indicator_of_notMem
    intro hu'
    exact hu ((Set.Finite.mem_toFinset _).mpr ⟨x, hv, hu'⟩)

theorem periodization_memLp (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ)
    (p : ENNReal) (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] :
    MemLp (boxPeriodization B R) p μ := by
  obtain ⟨C, hC⟩ := periodization_bounded B hB R
  exact .of_bound (measurable_periodization B R).aestronglyMeasurable C (.of_forall hC)

theorem fundamental_integral (B : RationalBasis n) (hB : B.det ≠ 0) (f : (Fin n → ℝ) → ℝ) :
    (∫ t, f t ∂boxFundamentalMeasure B hB) =
      (covolume B)⁻¹ * ∫ t in boxFundamentalDomain B hB, f t := by
  simp [boxFundamentalMeasure, integral_smul_measure, ENNReal.toReal_inv, covolume_nonneg]

/-- Unfold a periodized integrable density against physical Lebesgue measure. -/
theorem unfold_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : RationalBasis n) (hB : B.det ≠ 0) {f : (Fin n → ℝ) → E} (hf : Integrable f) :
    (∫ t in boxFundamentalDomain B hB, ∑' w : realLattice B, f (w.1 + t)) = ∫ t, f t := by
  let : Countable (realLattice B) := (latticeRealEquiv B).symm.injective.countable
  have hD : IsAddFundamentalDomain (realLattice B) (boxFundamentalDomain B hB) volume := by
    rw [realLattice_eq_span_basis B hB]
    exact ZSpan.isAddFundamentalDomain _ _
  let : VAddInvariantMeasure (realLattice B) (Fin n → ℝ) volume :=
    inferInstanceAs (VAddInvariantMeasure (realLattice B).toAddSubgroup (Fin n → ℝ) volume)
  rw [integral_tsum]
  · exact (hD.integral_eq_tsum'' f hf).symm
  · intro w
    exact (hf.comp_add_left w.val).integrableOn.aestronglyMeasurable
  · exact (hD.lintegral_eq_tsum'' (fun t => ‖f t‖ₑ)) ▸ hf.hasFiniteIntegral.ne

theorem mean (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R) :
    (∫ t, boxPeriodization B R t ∂boxFundamentalMeasure B hB) = boxMean B R := by
  rw [fundamental_integral]
  simp_rw [periodization_eq]
  rw [unfold_integral B hB (integrable_chi R), chi, integral_indicator (measurableSet_box R),
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_box R hR.le]
  simp [boxMean, div_eq_inv_mul]

end LinftySVP.Layered.Proofs.BoxPeriodization
