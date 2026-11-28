import LinftySVP.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Independent leaf proposals

The laws in this file use T10's occurrence lists and finite PMFs. A proposal
contributes zero or one occurrence. Different successful proposals remain
different occurrences, including when their values agree. These are reference
laws; they do not add a random instruction to the RAM model.
-/

noncomputable section
open scoped BigOperators Classical

namespace LinftySVP.Moments

namespace OccurrenceList

def empty {α : Type*} : OccurrenceList α := ⟨0, Fin.elim0⟩

def prepend {α : Type*} (a : α) (L : OccurrenceList α) : OccurrenceList α :=
  ⟨L.length + 1, Fin.cases a L.value⟩

def pushOption {α : Type*} (o : Option α) (L : OccurrenceList α) : OccurrenceList α :=
  match o with
  | none => L
  | some a => L.prepend a

@[simp] theorem count_empty {α : Type*} (x : α) : (empty : OccurrenceList α).count x = 0 := by
  simp [count_eq_sum, empty]

@[simp] theorem count_prepend {α : Type*} (a : α) (L : OccurrenceList α) (x : α) :
    (L.prepend a).count x = (if a = x then 1 else 0) + L.count x := by
  simp only [count_eq_sum, prepend]
  rw [Fin.sum_univ_succ]
  rfl

theorem count_pushOption_real {α : Type*} (o : Option α) (L : OccurrenceList α) (x : α) :
    ((L.pushOption o).count x : ℝ) =
      (if o = some x then 1 else 0) + (L.count x : ℝ) := by
  cases o <;> simp [pushOption, count_prepend]

theorem pairCount_pushOption_real {α : Type*} (o : Option α)
    (L : OccurrenceList α) (x y : α) :
    ((L.pushOption o).pairCount x y : ℝ) = (L.pairCount x y : ℝ) +
      (if o = some x then 1 else 0) * (L.count y : ℝ) +
      (if o = some y then 1 else 0) * (L.count x : ℝ) := by
  rw [pairCount_real, count_pushOption_real, count_pushOption_real, pairCount_real]
  cases o with
  | none => simp
  | some a =>
    by_cases hx : a = x <;> by_cases hy : a = y <;> by_cases hxy : x = y <;>
      simp_all <;> ring

end OccurrenceList

/-- The one-proposal mass at `x`, including rejection. -/
def trialWeight {α : Type*} (p : FiniteLaw (Option α)) (x : α) : ℝ :=
  p.expect (fun o => if o = some x then 1 else 0)

/-- Each recursive product uses fresh private randomness. Retained proposals
receive unique output-position IDs in proposal order. -/
def independentTrials {α : Type*} (p : FiniteLaw (Option α)) : ℕ → RandomList α
  | 0 => FiniteLaw.pure OccurrenceList.empty
  | M + 1 => (p.prod (independentTrials p M)).map (fun z => z.2.pushOption z.1)

theorem firstMoment_independentTrials_succ {α : Type*}
    (p : FiniteLaw (Option α)) (M : ℕ) (x : α) :
    firstMoment (independentTrials p (M + 1)) x =
      trialWeight p x + firstMoment (independentTrials p M) x := by
  unfold firstMoment
  rw [independentTrials, FiniteLaw.expect_map]
  change (p.prod (independentTrials p M)).expect (fun z =>
    ((z.2.pushOption z.1).count x : ℝ)) = _
  simp_rw [OccurrenceList.count_pushOption_real]
  rw [FiniteLaw.expect_add, FiniteLaw.expect_prod, FiniteLaw.expect_prod]
  dsimp only
  simp only [FiniteLaw.expect_const]
  congr 1
  apply p.expect_congr
  intro a _
  split_ifs <;> exact FiniteLaw.expect_const _ _

theorem factorialMoment_independentTrials_succ {α : Type*}
    (p : FiniteLaw (Option α)) (M : ℕ) (x y : α) :
    factorialMoment (independentTrials p (M + 1)) x y =
      factorialMoment (independentTrials p M) x y +
        trialWeight p x * firstMoment (independentTrials p M) y +
        trialWeight p y * firstMoment (independentTrials p M) x := by
  unfold factorialMoment
  rw [independentTrials, FiniteLaw.expect_map]
  change (p.prod (independentTrials p M)).expect (fun z =>
    ((z.2.pushOption z.1).pairCount x y : ℝ)) = _
  simp_rw [OccurrenceList.pairCount_pushOption_real]
  rw [FiniteLaw.expect_add, FiniteLaw.expect_add]
  have hx := FiniteLaw.expect_prod_mul p (independentTrials p M)
    (fun o => if o = some x then (1 : ℝ) else 0) (fun L => (L.count y : ℝ))
  have hy := FiniteLaw.expect_prod_mul p (independentTrials p M)
    (fun o => if o = some y then (1 : ℝ) else 0) (fun L => (L.count x : ℝ))
  rw [hx, hy, FiniteLaw.expect_prod]
  simp only [FiniteLaw.expect_const]
  rfl

theorem firstMoment_independentTrials {α : Type*}
    (p : FiniteLaw (Option α)) (M : ℕ) (x : α) :
    firstMoment (independentTrials p M) x = (M : ℝ) * trialWeight p x := by
  induction M with
  | zero => simp [independentTrials, firstMoment]
  | succ M ih => rw [firstMoment_independentTrials_succ, ih]; push_cast; ring

/-- Exact ordered distinct-proposal formula, also when `x = y`. -/
theorem factorialMoment_independentTrials {α : Type*}
    (p : FiniteLaw (Option α)) (M : ℕ) (x y : α) :
    factorialMoment (independentTrials p M) x y =
      (M : ℝ) * ((M : ℝ) - 1) * trialWeight p x * trialWeight p y := by
  induction M with
  | zero => simp [independentTrials, factorialMoment, OccurrenceList.pairCount_real]
  | succ M ih =>
    rw [factorialMoment_independentTrials_succ, ih,
      firstMoment_independentTrials, firstMoment_independentTrials]
    push_cast
    ring

theorem independentTrials_supported {α : Type*} (p : FiniteLaw (Option α))
    (s : Set α) (hp : ∀ o ∈ p.support, ∀ x, o = some x → x ∈ s)
    (M : ℕ) (L : OccurrenceList α) (hL : L ∈ (independentTrials p M).support) :
    L.SupportedOn s := by
  induction M generalizing L with
  | zero =>
    have h : L = OccurrenceList.empty := by
      simpa [independentTrials, FiniteLaw.mem_support, FiniteLaw.pure] using hL
    subst L
    intro i
    exact Fin.elim0 i
  | succ M ih =>
    rcases (PMF.mem_support_map_iff _ _ _).mp
      ((FiniteLaw.mem_support _ _).mp hL) with ⟨⟨o, K⟩, hK, rfl⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp hK with ⟨o', ho', hmap⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp hmap with ⟨K', hK', he⟩
    cases he
    have hs := ih K ((FiniteLaw.mem_support _ _).mpr hK')
    cases o with
    | none => exact hs
    | some a =>
      intro i
      refine Fin.cases ?_ (fun j => hs j) i
      exact hp _ ((FiniteLaw.mem_support _ _).mpr ho') a rfl

/-- A genuine Bernoulli reference law. Rational instances can use T22's
published rational Bernoulli instead: all subsequent results accept a law. -/
def leafCoin (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : FiniteLaw Bool :=
  FiniteLaw.ofFintype (PMF.ofFintype
    (fun b => if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_add hq (sub_nonneg.mpr hq1)]
      simp))

theorem leafCoin_expect (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (f : Bool → ℝ) :
    (leafCoin q hq hq1).expect f = (1 - q) * f false + q * f true := by
  rw [leafCoin, FiniteLaw.expect_ofFintype, Fintype.sum_bool]
  simp only [PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
    ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
  ring

/-- Round/validate a proposal, then toss a private retention coin. -/
def retainedProposal {Ω α : Type*} (p : FiniteLaw Ω) (coin : FiniteLaw Bool)
    (proposal : Ω → Option α) : FiniteLaw (Option α) :=
  (p.prod coin).map (fun z => if z.2 then proposal z.1 else none)

theorem retainedProposal_weight {Ω α : Type*} (p : FiniteLaw Ω)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (proposal : Ω → Option α) (x : α) :
    trialWeight (retainedProposal p (leafCoin q hq hq1) proposal) x =
      q * p.expect (fun w => if proposal w = some x then 1 else 0) := by
  rw [trialWeight, retainedProposal, FiniteLaw.expect_map, FiniteLaw.expect_prod]
  simp only [Function.comp_apply]
  simp_rw [leafCoin_expect]
  simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, mul_zero, zero_add]
  exact p.expect_const_mul q _

theorem leaf_factorial_exact {α : Type*} (p : FiniteLaw (Option α))
    (M : ℕ) (hM : 0 < M) (b : ℝ) (x y : α)
    (hx : trialWeight p x = b) (hy : trialWeight p y = b) :
    factorialMoment (independentTrials p M) x y =
      (1 - 1 / (M : ℝ)) * ((M : ℝ) * b) ^ 2 := by
  rw [factorialMoment_independentTrials, hx, hy]
  field_simp

theorem leaf_factorial_le {α : Type*} (p : FiniteLaw (Option α))
    (M : ℕ) (b : ℝ) (x y : α)
    (hx : trialWeight p x = b) (hy : trialWeight p y = b) :
    factorialMoment (independentTrials p M) x y ≤ ((M : ℝ) * b) ^ 2 := by
  rw [factorialMoment_independentTrials, hx, hy]
  nlinarith [sq_nonneg b, mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) (sq_nonneg b)]

/-- The paper's proposal count and retention parameter. -/
def leafProposalCount (N volume boxVolume : ℝ) : ℕ := ⌈N * volume / boxVolume⌉₊

def leafRetention (N volume boxVolume : ℝ) : ℝ :=
  N * volume / ((leafProposalCount N volume boxVolume : ℝ) * boxVolume)

theorem leafProposalCount_pos {N volume boxVolume : ℝ}
    (hN : 0 < N) (hV : 0 < volume) (hB : 0 < boxVolume) :
    0 < leafProposalCount N volume boxVolume :=
  Nat.ceil_pos.mpr (div_pos (mul_pos hN hV) hB)

theorem leafRetention_mem_unitInterval {N volume boxVolume : ℝ}
    (hN : 0 < N) (hV : 0 < volume) (hB : 0 < boxVolume) :
    0 ≤ leafRetention N volume boxVolume ∧ leafRetention N volume boxVolume ≤ 1 := by
  have hM := leafProposalCount_pos hN hV hB
  have hm : (0 : ℝ) < leafProposalCount N volume boxVolume := by exact_mod_cast hM
  refine ⟨le_of_lt (div_pos (mul_pos hN hV) (mul_pos hm hB)), ?_⟩
  apply (div_le_one (mul_pos hm hB)).mpr
  exact (div_le_iff₀ hB).mp (Nat.le_ceil (N * volume / boxVolume))

theorem leaf_intensity_identity {N volume boxVolume D : ℝ}
    (hN : 0 < N) (hV : 0 < volume) (hB : 0 < boxVolume) :
    (leafProposalCount N volume boxVolume : ℝ) *
      (leafRetention N volume boxVolume * (D / volume)) = N * D / boxVolume := by
  have hM : (leafProposalCount N volume boxVolume : ℝ) ≠ 0 := by
    exact_mod_cast (leafProposalCount_pos hN hV hB).ne'
  unfold leafRetention
  field_simp

theorem leafProposalCount_le {N : ℕ} {volume boxVolume C : ℝ}
    (hB : 0 < boxVolume) (hV : volume ≤ C * boxVolume)
    (k : ℕ) (hk : C ≤ k) :
    leafProposalCount N volume boxVolume ≤ N * k := by
  apply Nat.ceil_le.mpr
  calc
    (N : ℝ) * volume / boxVolume = (N : ℝ) * (volume / boxVolume) := by ring
    _ ≤ (N : ℝ) * C := mul_le_mul_of_nonneg_left ((div_le_iff₀ hB).mpr hV) (Nat.cast_nonneg _)
    _ ≤ (N : ℝ) * k := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
    _ = ((N * k : ℕ) : ℝ) := by norm_cast

/-- A uniform explicit constant under the paper's wide-leaf condition. -/
theorem leaf_volumeRatio_le_three {n : ℕ} (hn : 1 ≤ n) {F R : ℝ}
    (hF : 0 ≤ F) (hR : 0 < R) (hwide : 2 * (n : ℝ) ^ 2 * F ≤ R) :
    (1 + F / R) ^ n ≤ 3 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfrac : 0 ≤ F / R := div_nonneg hF hR.le
  have hnF : (n : ℝ) * F ≤ R := by
    have h : (n : ℝ) * F ≤ 2 * (n : ℝ) ^ 2 * F := by
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hF]
    exact h.trans hwide
  have hexp : (n : ℝ) * (F / R) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_one hR).mpr hnF
  calc
    (1 + F / R) ^ n ≤ (Real.exp (F / R)) ^ n := by
      apply pow_le_pow_left₀ (by linarith)
      linarith [Real.add_one_le_exp (F / R)]
    _ = Real.exp ((n : ℝ) * (F / R)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp
    _ ≤ 3 := Real.exp_one_lt_three.le

theorem leafProposalCount_le_three_mul {N n : ℕ} (hn : 1 ≤ n) {F R : ℝ}
    (hF : 0 ≤ F) (hR : 0 < R) (hwide : 2 * (n : ℝ) ^ 2 * F ≤ R) :
    leafProposalCount N ((2 * (R + F)) ^ n) ((2 * R) ^ n) ≤ 3 * N := by
  have hbox : 0 < (2 * R) ^ n := pow_pos (by linarith) _
  have hid : (2 * (R + F)) ^ n = (1 + F / R) ^ n * (2 * R) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hvol : (2 * (R + F)) ^ n ≤ 3 * (2 * R) ^ n := by
    rw [hid]
    exact mul_le_mul_of_nonneg_right (leaf_volumeRatio_le_three hn hF hR hwide) hbox.le
  simpa [Nat.mul_comm] using leafProposalCount_le (N := N) hbox hvol 3 (by norm_num)

end LinftySVP.Moments
