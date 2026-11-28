import LinftySVP.Layered.Enumeration.Proofs.Cardinality
import LinftySVP.Layered.Main.Theorem

/-! # Simultaneous coverage by independent reporting rounds

Each round draws its own counted result. Its report set can have any joint law. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm
open scoped ENNReal BigOperators

variable {α β : Type*} {n : ℕ}

/-- The union of the reports of exactly `m` fresh invocations of `trial`. -/
def reportRounds [DecidableEq β] (trial : Comp α) (reports : α → Finset β) :
    ℕ → Comp (Finset β)
  | 0 => Comp.pure ∅
  | m + 1 => (reportRounds trial reports m).bind fun seen =>
      trial.bind fun a => Comp.pure (seen ∪ reports a)

/-- Fixing one target makes the all-round miss probability an exact power. -/
theorem reportRounds_miss_eq_pow [DecidableEq β] (trial : Comp α) (reports : α → Finset β)
    (v : β) (m : ℕ) :
    (reportRounds trial reports m).value.toOuterMeasure {seen | v ∉ seen} =
      (trial.value.toOuterMeasure {a | v ∉ reports a}) ^ m := by
  classical
  induction m with
  | zero => simp [reportRounds, PMF.toOuterMeasure_pure_apply]
  | succ m ih =>
    have step (seen : Finset β) :
        (trial.bind fun a => Comp.pure (seen ∪ reports a)).value.toOuterMeasure {t | v ∉ t} =
          if v ∈ seen then 0 else trial.value.toOuterMeasure {a | v ∉ reports a} := by
      rw [Comp.value_bind]
      simp only [Comp.value_pure]
      change (trial.value.map (fun a => seen ∪ reports a)).toOuterMeasure _ = _
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hv : v ∈ seen <;> simp [Set.preimage, hv]
    calc
      _ = (reportRounds trial reports m).value.toOuterMeasure {seen | v ∉ seen} *
            trial.value.toOuterMeasure {a | v ∉ reports a} := by
        rw [reportRounds, Comp.value_bind, PMF.toOuterMeasure_bind_apply]
        simp_rw [step]
        rw [PMF.toOuterMeasure_apply (reportRounds trial reports m).value,
          ← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro seen
        by_cases hv : v ∈ seen <;> simp [Set.indicator, hv]
      _ = _ := by rw [ih, pow_succ]

theorem reportRounds_miss_le [DecidableEq β] (trial : Comp α) (reports : α → Finset β)
    (v : β) (hit : (2 / 3 : ℝ≥0∞) ≤ trial.value.toOuterMeasure {a | v ∈ reports a}) (m : ℕ) :
    (reportRounds trial reports m).value.toOuterMeasure {seen | v ∉ seen} ≤
      (1 / 3 : ℝ≥0∞) ^ m := by
  rw [reportRounds_miss_eq_pow]
  apply ENNReal.pow_le_pow_left
  calc
    _ = 1 - trial.value.toOuterMeasure {a | v ∈ reports a} :=
      Amplification.probability_compl trial.value {a | v ∈ reports a}
    _ ≤ 1 - (2 / 3 : ℝ≥0∞) := tsub_le_tsub_left hit 1
    _ = 1 / 3 := by
      symm
      apply ENNReal.eq_sub_of_add_eq' (by simp)
      rw [add_comm]
      exact Amplification.two_thirds_add_one_third

/-- A union bound on any one joint law of reported vectors. -/
theorem shortest_miss_union_le (B : RationalBasis n) (hb : ValidInput B)
    (p : PMF α) (reported : α → Finset (Vec n)) (ε : ℝ≥0∞)
    (h : ∀ v ∈ shortestSet B, p.toOuterMeasure {a | v ∉ reported a} ≤ ε) :
    p.toOuterMeasure {a | ∃ v ∈ shortestSet B, v ∉ reported a} ≤
      ((3 ^ n - 1 : ℕ) : ℝ≥0∞) * ε := by
  classical
  let _ := (shortestSet_finite B hb).fintype
  let miss (v : shortestSet B) := {a : α | v.val ∉ reported a}
  calc
    _ ≤ p.toOuterMeasure (⋃ v : shortestSet B, miss v) := by
      apply p.toOuterMeasure.mono
      rintro a ⟨v, hv, hm⟩
      exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hm⟩
    _ ≤ ∑ v, p.toOuterMeasure (miss v) := MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : shortestSet B, ε := Finset.sum_le_sum fun v _ => h v.val v.property
    _ = (Fintype.card (shortestSet B) : ℝ≥0∞) * ε := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast shortestSet_fintype_card_le B hb

/-- The exclusion of the origin gives a strict inequality after `n + r` rounds. -/
theorem shortest_miss_bound_add_lt (n r : ℕ) :
    ((3 ^ n - 1 : ℕ) : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ (n + r) < (1 / 3 : ℝ≥0∞) ^ r := by
  calc
    _ < ((3 ^ n : ℕ) : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ (n + r) := by
      apply ENNReal.mul_lt_mul_left (pow_ne_zero _ (by norm_num)) (by finiteness)
      exact_mod_cast (Nat.sub_lt (by positivity) (by decide))
    _ = _ := by
      simp only [Nat.cast_pow, Nat.cast_ofNat, one_div, pow_add, ← mul_assoc,
        ← mul_pow, ENNReal.mul_inv_cancel (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num), one_pow,
        one_mul]

/-- A report set can contain other legal vectors as well as the shortest ones. -/
def CoversShortest (B : RationalBasis n) (seen : Finset (Vec n)) : Prop :=
  ∀ v ∈ shortestSet B, v ∈ seen

private theorem compl_coversShortest (B : RationalBasis n) :
    {s : Finset (Vec n) | CoversShortest B s}ᶜ = {s | ∃ v ∈ shortestSet B, v ∉ s} := by
  classical
  ext s
  simp [CoversShortest, not_forall]

variable (B : RationalBasis n) (hb : ValidInput B) (trial : Comp α)
  (reports : α → Finset (Vec n))
  (hit : ∀ v ∈ shortestSet B, (2 / 3 : ℝ≥0∞) ≤ trial.value.toOuterMeasure {a | v ∈ reports a})
include hb hit

theorem reportRounds_exists_miss_le (m : ℕ) :
    (reportRounds trial reports m).value.toOuterMeasure {seen | ∃ v ∈ shortestSet B, v ∉ seen} ≤
      ((3 ^ n - 1 : ℕ) : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ m :=
  shortest_miss_union_le B hb _ id _ fun v hv => reportRounds_miss_le trial reports v (hit v hv) m

theorem reportRounds_exists_miss_add_lt (r : ℕ) :
    (reportRounds trial reports (n + r)).value.toOuterMeasure
      {seen | ∃ v ∈ shortestSet B, v ∉ seen} < (1 / 3 : ℝ≥0∞) ^ r :=
  (reportRounds_exists_miss_le B hb trial reports hit (n + r)).trans_lt (shortest_miss_bound_add_lt n r)

theorem reportRounds_exists_miss_lt_one_third :
    (reportRounds trial reports (n + 1)).value.toOuterMeasure
      {seen | ∃ v ∈ shortestSet B, v ∉ seen} < (1 / 3 : ℝ≥0∞) := by
  simpa only [pow_one] using reportRounds_exists_miss_add_lt B hb trial reports hit 1

theorem reportRounds_cover_two_thirds :
    (2 / 3 : ℝ≥0∞) ≤ (reportRounds trial reports (n + 1)).value.toOuterMeasure
      {seen | CoversShortest B seen} := by
  apply LinftySVP.Main.success_two_thirds
  rw [compl_coversShortest]
  exact (reportRounds_exists_miss_lt_one_third B hb trial reports hit).le

end LinftySVP.Layered.Enumeration
