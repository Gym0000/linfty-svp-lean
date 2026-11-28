import LinftySVP.Moments.Tree
import LinftySVP.Geometry.TargetMidpoints
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extracting a one-to-one target relation

The two occurrence lists are sampled with private randomness after their common
conditioning data have been fixed.  A target is a finite one-to-one relation of
values; repeated occurrences of one value retain their full multiplicity.
The probability estimate is proved from the first and factorial second moments
of the two actual finite laws.
-/

noncomputable section

open scoped BigOperators Classical

namespace LinftySVP.Moments.Target

variable {α β Ω I : Type*}

/-- Real probability of an event under the actual finite PMF. -/
def probability (p : FiniteLaw Ω) (E : Ω → Prop) : ℝ :=
  p.expect (fun ω => if E ω then 1 else 0)

/-- This is exactly the sum of the PMF weights of event outcomes. -/
theorem probability_eq_sum (p : FiniteLaw Ω) (E : Ω → Prop) :
    probability p E = ∑ ω ∈ p.support.filter E, (p.pmf ω).toReal := by
  simp only [probability, FiniteLaw.expect, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp

theorem probability_compl (p : FiniteLaw Ω) (E : Ω → Prop) :
    probability p (fun ω => ¬ E ω) = 1 - probability p E := by
  unfold probability
  calc
    _ = p.expect (fun ω => 1 - if E ω then (1 : ℝ) else 0) := by
      apply p.expect_congr
      intro ω _
      by_cases h : E ω <;> simp [h]
    _ = _ := by rw [p.expect_sub, p.expect_const]

theorem probability_nonneg (p : FiniteLaw Ω) (E : Ω → Prop) :
    0 ≤ probability p E := by
  apply p.expect_nonneg
  intro ω _
  split_ifs <;> norm_num

theorem probability_mono (p : FiniteLaw Ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ p.support, E ω → F ω) : probability p E ≤ probability p F := by
  apply p.expect_mono
  intro ω hω
  by_cases hE : E ω
  · simp [hE, h ω hω hE]
  · simp only [hE, ite_false]
    split_ifs <;> norm_num

/-- The finite-sum second moment inequality, including the event indicator.
No positivity probability is supplied as an assumption. -/
theorem expect_sq_le_probability_mul (p : FiniteLaw Ω) (f : Ω → ℝ)
    (hf : ∀ ω ∈ p.support, 0 ≤ f ω) :
    (p.expect f) ^ 2 ≤ probability p (fun ω => 0 < f ω) *
      p.expect (fun ω => f ω ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul p.support
  · intro ω _
    exact mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split_ifs <;> norm_num)
  · intro ω _
    exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  · intro ω hω
    by_cases h : 0 < f ω
    · simp only [ite_eq_left h, mul_one]
      nlinarith
    · have hz : f ω = 0 := le_antisymm (le_of_not_gt h) (hf ω hω)
      simp [hz]

/-- An indexed finite relation, with both coordinate projections injective on
the relation.  This includes an arbitrary finite matching, without requiring
the ambient value types to be finite. -/
def OneToOne (s : Finset I) (left : I → α) (right : I → β) : Prop :=
  Set.InjOn left (s : Set I) ∧ Set.InjOn right (s : Set I)

/-- Number of related pairs, with all occurrence multiplicities. -/
def relationMass (s : Finset I) (left : I → α) (right : I → β)
    (L : OccurrenceList α) (R : OccurrenceList β) : ℝ :=
  ∑ i ∈ s, (L.count (left i) : ℝ) * R.count (right i)

theorem relationMass_nonneg (s : Finset I) (left : I → α) (right : I → β)
    (L : OccurrenceList α) (R : OccurrenceList β) :
    0 ≤ relationMass s left right L R := by
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem relationMass_pos_iff (s : Finset I) (left : I → α) (right : I → β)
    (L : OccurrenceList α) (R : OccurrenceList β) :
    0 < relationMass s left right L R ↔
      ∃ i ∈ s, ∃ a : L.ID, ∃ b : R.ID,
        L.value a = left i ∧ R.value b = right i := by
  rw [relationMass, Finset.sum_pos_iff_of_nonneg
    (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  constructor
  · rintro ⟨i, hi, h⟩
    have hp : 0 < (L.count (left i) : ℝ) ∧ 0 < (R.count (right i) : ℝ) := by
      rcases mul_pos_iff.mp h with hp | hp
      · exact hp
      · exact False.elim ((not_lt_of_ge (Nat.cast_nonneg _)) hp.1)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by exact_mod_cast hp.1)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by exact_mod_cast hp.2)
    exact ⟨i, hi, a, b, (L.mem_idsAt _ _).mp ha, (R.mem_idsAt _ _).mp hb⟩
  · rintro ⟨i, hi, a, b, ha, hb⟩
    refine ⟨i, hi, mul_pos ?_ ?_⟩
    · exact_mod_cast (Finset.card_pos.mpr ⟨a, (L.mem_idsAt _ _).mpr ha⟩)
    · exact_mod_cast (Finset.card_pos.mpr ⟨b, (R.mem_idsAt _ _).mpr hb⟩)

theorem relationMass_expect (p : RandomList α) (q : RandomList β)
    (s : Finset I) (left : I → α) (right : I → β) :
    (p.prod q).expect (fun z => relationMass s left right z.1 z.2) =
      ∑ i ∈ s, firstMoment p (left i) * firstMoment q (right i) := by
  simp only [relationMass]
  rw [Merge.expect_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact FiniteLaw.expect_prod_mul p q (fun L => (L.count (left i) : ℝ))
    (fun R => (R.count (right i) : ℝ))

theorem relationMass_sq_expect (p : RandomList α) (q : RandomList β)
    (s : Finset I) (left : I → α) (right : I → β) :
    (p.prod q).expect (fun z => (relationMass s left right z.1 z.2) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s,
        secondMoment p (left i) (left j) * secondMoment q (right i) (right j) := by
  have hs (L : OccurrenceList α) (R : OccurrenceList β) :
      (relationMass s left right L R) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s,
          ((L.count (left i) : ℝ) * L.count (left j)) *
            ((R.count (right i) : ℝ) * R.count (right j)) := by
    simp only [relationMass, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hs, Merge.expect_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact FiniteLaw.expect_prod_mul p q
    (fun L => (L.count (left i) : ℝ) * L.count (left j))
    (fun R => (R.count (right i) : ℝ) * R.count (right j))

theorem relationMass_mean {p : RandomList α} {q : RandomList β}
    {u : Finset α} {v : Finset β} {A K : ℝ}
    (hp : MomentBounds p u A K) (hq : MomentBounds q v A K)
    (s : Finset I) (left : I → α) (right : I → β)
    (hl : ∀ i ∈ s, left i ∈ u) (hr : ∀ i ∈ s, right i ∈ v) :
    (p.prod q).expect (fun z => relationMass s left right z.1 z.2) =
      A ^ 2 * (s.card : ℝ) := by
  rw [relationMass_expect]
  calc
    _ = ∑ _i ∈ s, A ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hp.mean_eq _ (hl i hi), hq.mean_eq _ (hr i hi), pow_two]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The ordinary second moment is nonnegative, independently of any bound. -/
theorem secondMoment_nonneg (p : RandomList α) (x y : α) :
    0 ≤ secondMoment p x y := by
  exact p.expect_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The only extra terms in the target second moment come from the same
relation index.  The one-to-one hypotheses identify both value diagonals
with this true relation diagonal. -/
theorem relationMass_second_le {p : RandomList α} {q : RandomList β}
    {u : Finset α} {v : Finset β} {A K : ℝ}
    (hp : MomentBounds p u A K) (hq : MomentBounds q v A K)
    (s : Finset I) (left : I → α) (right : I → β)
    (hrel : OneToOne s left right)
    (hl : ∀ i ∈ s, left i ∈ u) (hr : ∀ i ∈ s, right i ∈ v) :
    (p.prod q).expect (fun z => (relationMass s left right z.1 z.2) ^ 2) ≤
      K ^ 2 * (A ^ 2 * (s.card : ℝ)) ^ 2 +
        (2 * K * A + 1) * (A ^ 2 * (s.card : ℝ)) := by
  rw [relationMass_sq_expect]
  have hpoint (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) :
      secondMoment p (left i) (left j) * secondMoment q (right i) (right j) ≤
        (K * A ^ 2) ^ 2 + if i = j then 2 * K * A ^ 3 + A ^ 2 else 0 := by
    have hli : left i = left j ↔ i = j :=
      ⟨fun h => hrel.1 hi hj h, congrArg left⟩
    have hri : right i = right j ↔ i = j :=
      ⟨fun h => hrel.2 hi hj h, congrArg right⟩
    have hp' : secondMoment p (left i) (left j) ≤
        K * A ^ 2 + if i = j then A else 0 := by
      simpa only [hli] using hp.second_le (hl i hi) (hl j hj)
    have hq' : secondMoment q (right i) (right j) ≤
        K * A ^ 2 + if i = j then A else 0 := by
      simpa only [hri] using hq.second_le (hr i hi) (hr j hj)
    have hb : 0 ≤ K * A ^ 2 + if i = j then A else 0 := by
      exact add_nonneg (mul_nonneg (le_trans (by norm_num) hp.factor_one_le) (sq_nonneg A))
        (by split_ifs; exact hp.intensity_nonneg; norm_num)
    calc
      _ ≤ (K * A ^ 2 + if i = j then A else 0) *
          (K * A ^ 2 + if i = j then A else 0) :=
        mul_le_mul hp' hq' (secondMoment_nonneg q _ _) hb
      _ = _ := by split_ifs <;> ring
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s,
        ((K * A ^ 2) ^ 2 + if i = j then 2 * K * A ^ 3 + A ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum (fun j hj => hpoint i hi j hj)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq]
      simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      ring

/-- A convenient expression of the target mass. -/
def mass (A : ℝ) (J : ℕ) : ℝ := A ^ 2 * J

theorem mass_pos {A : ℝ} (hA : 0 < A) {J : ℕ} (hJ : 0 < J) :
    0 < mass A J := by
  exact mul_pos (sq_pos_of_pos hA) (by exact_mod_cast hJ)

/-- Increasing the available target mass improves the extraction lower bound. -/
theorem extraction_bound_mono {M₀ M ε : ℝ} (hM₀ : 0 < M₀) (hM : M₀ ≤ M) :
    Real.exp (-2 * ε) / (1 + (Real.sqrt M₀)⁻¹) ^ 2 ≤
      Real.exp (-2 * ε) / (1 + (Real.sqrt M)⁻¹) ^ 2 := by
  have hs₀ : 0 < Real.sqrt M₀ := Real.sqrt_pos.mpr hM₀
  have hi : (Real.sqrt M)⁻¹ ≤ (Real.sqrt M₀)⁻¹ :=
    inv_anti₀ hs₀ (Real.sqrt_le_sqrt hM)
  have hd : (1 + (Real.sqrt M)⁻¹) ^ 2 ≤ (1 + (Real.sqrt M₀)⁻¹) ^ 2 := by
    nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr (hM₀.trans_le hM)), inv_pos.mpr hs₀]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hd

/-- The scalar estimate that turns the exact diagonal contribution into the
square-root denominator.  Its use of `J ≥ 1` is why target mass alone suffices. -/
theorem second_bound_le_sqrt_bound {A K : ℝ} {J : ℕ}
    (hA : 0 ≤ A) (hK : 1 ≤ K) (hJ : 0 < J) :
    K ^ 2 * (mass A J) ^ 2 + (2 * K * A + 1) * mass A J ≤
      K ^ 2 * (mass A J + Real.sqrt (mass A J)) ^ 2 := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hM : 0 ≤ mass A J := mul_nonneg (sq_nonneg A) (Nat.cast_nonneg J)
  have hAsq : A ^ 2 ≤ mass A J := by
    dsimp [mass]
    nlinarith [mul_le_mul_of_nonneg_left hJ' (sq_nonneg A)]
  have hAs : A ≤ Real.sqrt (mass A J) := (Real.le_sqrt hA hM).mpr hAsq
  have hKK : K ≤ K ^ 2 := by nlinarith
  have ht : 2 * K * A + 1 ≤ 2 * K ^ 2 * Real.sqrt (mass A J) + K ^ 2 := by
    nlinarith
  nlinarith [Real.sq_sqrt hM]

/-- Second-moment extraction for any actual finite experiment whose mass and
second moment have been proved.  This is a reusable probability inequality;
the relation-specific theorem below supplies both moments from `MomentBounds`. -/
theorem probability_pos_ge_of_moments (p : FiniteLaw Ω) (f : Ω → ℝ)
    (hf : ∀ ω ∈ p.support, 0 ≤ f ω) {M K : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hmean : p.expect f = M)
    (hsecond : p.expect (fun ω => f ω ^ 2) ≤
      K ^ 2 * (M + Real.sqrt M) ^ 2) :
    1 / (K ^ 2 * (1 + (Real.sqrt M)⁻¹) ^ 2) ≤
      probability p (fun ω => 0 < f ω) := by
  have hsM := Real.sq_sqrt hM.le
  have hident : M * (1 + (Real.sqrt M)⁻¹) = M + Real.sqrt M := by
    field_simp
    nlinarith
  have hc := expect_sq_le_probability_mul p f hf
  rw [hmean] at hc
  have hc' : M ^ 2 ≤ probability p (fun ω => 0 < f ω) *
      (K ^ 2 * (M + Real.sqrt M) ^ 2) :=
    hc.trans (mul_le_mul_of_nonneg_left hsecond (probability_nonneg p (fun ω => 0 < f ω)))
  have he : K ^ 2 * (M + Real.sqrt M) ^ 2 =
      (K ^ 2 * (1 + (Real.sqrt M)⁻¹) ^ 2) * M ^ 2 := by
    rw [← hident]
    ring
  rw [he] at hc'
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hM)).mp
  nlinarith [hc']

/-- Main extraction theorem in multiplicative-error form. Both independent
lists obey the T10 invariant with the same intensity and error factor. -/
theorem oneToOne_extraction {p : RandomList α} {q : RandomList β}
    {u : Finset α} {v : Finset β} {A K : ℝ}
    (hp : MomentBounds p u A K) (hq : MomentBounds q v A K)
    (s : Finset I) (left : I → α) (right : I → β)
    (hrel : OneToOne s left right)
    (hl : ∀ i ∈ s, left i ∈ u) (hr : ∀ i ∈ s, right i ∈ v)
    (hA : 0 < A) (hJ : 0 < s.card) :
    1 / (K ^ 2 * (1 + (Real.sqrt (mass A s.card))⁻¹) ^ 2) ≤
      probability (p.prod q) (fun z => 0 < relationMass s left right z.1 z.2) := by
  apply probability_pos_ge_of_moments (p.prod q)
    (fun z => relationMass s left right z.1 z.2)
    (fun z _ => relationMass_nonneg _ _ _ _ _)
    (mass_pos hA hJ) (lt_of_lt_of_le (by norm_num) hp.factor_one_le)
  · exact relationMass_mean hp hq s left right hl hr
  · exact (relationMass_second_le hp hq s left right hrel hl hr).trans
      (second_bound_le_sqrt_bound hA.le hp.factor_one_le hJ)

/-- The paper's exponential-error form.  Here `M = A² J` and the reciprocal
square root is the usual `M^(-1/2)`. -/
theorem oneToOne_exponential_extraction {p : RandomList α} {q : RandomList β}
    {u : Finset α} {v : Finset β} {A ε : ℝ}
    (hp : MomentBounds p u A (Real.exp ε))
    (hq : MomentBounds q v A (Real.exp ε))
    (s : Finset I) (left : I → α) (right : I → β)
    (hrel : OneToOne s left right)
    (hl : ∀ i ∈ s, left i ∈ u) (hr : ∀ i ∈ s, right i ∈ v)
    (hA : 0 < A) (hJ : 0 < s.card) :
    Real.exp (-2 * ε) / (1 + (Real.sqrt (mass A s.card))⁻¹) ^ 2 ≤
      probability (p.prod q) (fun z => 0 < relationMass s left right z.1 z.2) := by
  have he : Real.exp (-2 * ε) = 1 / (Real.exp ε) ^ 2 := by
    rw [show -2 * ε = -(ε + ε) by ring, Real.exp_neg, Real.exp_add]
    simp [pow_two, one_div]
  rw [he, div_div]
  exact oneToOne_extraction hp hq s left right hrel hl hr hA hJ

section Difference

variable [AddCommGroup α]

end Difference

section Build

variable {n : ℕ}

end Build

end LinftySVP.Moments.Target
