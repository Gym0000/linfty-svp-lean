import LinftySVP.Moments.Leaf
import LinftySVP.Geometry.BoxMoments
import Mathlib.Data.Fintype.EquivFin

/-!
# Independent full-pair differencing

The output identities are the retained pairs of child identities. Coins are
independent even when two pairs share an endpoint. All products of child laws
are formed after the common coset has been fixed.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal Classical

namespace LinftySVP.Moments.Merge

variable {α β I J : Type*}

/-- A finite collection of identities becomes a T10 occurrence list. The
enumeration is immaterial; values need not be injective. -/
def listOfFinset (s : Finset I) (value : I → α) : OccurrenceList α :=
  ⟨s.card, fun i => value ((s.equivFin.symm i : s) : I)⟩

theorem count_listOfFinset (s : Finset I) (value : I → α) (x : α) :
    ((listOfFinset s value).count x : ℝ) =
      ∑ i ∈ s, if value i = x then (1 : ℝ) else 0 := by
  rw [OccurrenceList.count_eq_sum]
  change ((∑ i : Fin s.card, if value ↑(s.equivFin.symm i) = x then 1 else 0 : ℕ) : ℝ) = _
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  calc
    _ = ∑ i : s, if value ↑i = x then (1 : ℝ) else 0 :=
      s.equivFin.symm.sum_comp _
    _ = _ := (Finset.sum_subtype s (fun _ => Iff.rfl)
      (fun i => if value i = x then (1 : ℝ) else 0)).symm

theorem listOfFinset_supported (s : Finset I) (value : I → α) (u : Set α)
    (h : ∀ i ∈ s, value i ∈ u) : (listOfFinset s value).SupportedOn u := by
  intro i
  exact h _ (s.equivFin.symm i).property

theorem prod_mem_support (p : FiniteLaw α) (r : FiniteLaw β) (a : α) (b : β) :
    (a,b) ∈ (p.prod r).support ↔ a ∈ p.support ∧ b ∈ r.support := by
  simp only [FiniteLaw.mem_support, PMF.mem_support_iff,
    FiniteLaw.prod_pmf_apply, ne_eq, mul_eq_zero, not_or]

theorem pairCount_listOfFinset (s : Finset I) (value : I → α) (x y : α) :
    ((listOfFinset s value).pairCount x y : ℝ) =
      ∑ i ∈ s, ∑ j ∈ s,
        if i ≠ j ∧ value i = x ∧ value j = y then (1 : ℝ) else 0 := by
  rw [OccurrenceList.pairCount_eq_sum]
  change ((∑ i : Fin s.card, ∑ j : Fin s.card,
    if i ≠ j ∧ value ↑(s.equivFin.symm i) = x ∧ value ↑(s.equivFin.symm j) = y
      then 1 else 0 : ℕ) : ℝ) = _
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  calc
    _ = ∑ i : s, ∑ j : s,
        if (i : I) ≠ j ∧ value i = x ∧ value j = y then (1 : ℝ) else 0 := by
      rw [← s.equivFin.symm.sum_comp]
      apply Finset.sum_congr rfl
      intro i _
      rw [← s.equivFin.symm.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      have he : i ≠ j ↔ (s.equivFin.symm i : I) ≠ s.equivFin.symm j := by
        simp only [ne_eq, Subtype.coe_inj, Equiv.apply_eq_iff_eq]
      simp only [he]
    _ = _ := by
      have hs (f : I → ℝ) : (∑ i : s, f i) = ∑ i ∈ s, f i :=
        (Finset.sum_subtype s (fun _ => Iff.rfl) f).symm
      calc
        _ = ∑ i : s, ∑ j ∈ s,
            if (i : I) ≠ j ∧ value i = x ∧ value j = y then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          exact hs (fun j => if (i : I) ≠ j ∧ value i = x ∧ value j = y
            then (1 : ℝ) else 0)
        _ = _ := hs (fun i => ∑ j ∈ s,
          if i ≠ j ∧ value i = x ∧ value j = y then (1 : ℝ) else 0)

/-- A genuine Bernoulli PMF, with success probability `q`. -/
def coin (q : ℝ≥0) (hq : q ≤ 1) : FiniteLaw Bool :=
  leafCoin q q.coe_nonneg (by exact_mod_cast hq)

theorem expect_coin (q : ℝ≥0) (hq : q ≤ 1) (f : Bool → ℝ) :
    (coin q hq).expect f = (q : ℝ) * f true + (1 - (q : ℝ)) * f false := by
  rw [coin, leafCoin_expect]
  ring

/-- Independent coins indexed by `Fin n`, constructed by fresh product draws. -/
def coins (q : ℝ≥0) (hq : q ≤ 1) : (n : ℕ) → FiniteLaw (Fin n → Bool)
  | 0 => FiniteLaw.pure Fin.elim0
  | n + 1 => ((coin q hq).prod (coins q hq n)).map
      (fun p => Fin.cases p.1 p.2)

theorem expect_coins_one (q : ℝ≥0) (hq : q ≤ 1) (n : ℕ) (i : Fin n) :
    (coins q hq n).expect (fun b => if b i then (1 : ℝ) else 0) = q := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [coins, FiniteLaw.expect_map, FiniteLaw.expect_prod]
    refine Fin.cases ?_ (fun i => ?_) i
    · change (coin q hq).expect (fun a => (coins q hq n).expect
        (fun _ => if a then (1 : ℝ) else 0)) = _
      simp_rw [FiniteLaw.expect_const]
      rw [expect_coin]
      simp
    · change (coin q hq).expect (fun _ => (coins q hq n).expect
        (fun b => if b i then (1 : ℝ) else 0)) = _
      simp_rw [ih i]
      exact FiniteLaw.expect_const _ _

theorem expect_coins_two (q : ℝ≥0) (hq : q ≤ 1) (n : ℕ)
    (i j : Fin n) (hij : i ≠ j) :
    (coins q hq n).expect (fun b =>
      (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0)) =
      (q : ℝ) ^ 2 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [coins, FiniteLaw.expect_map]
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij; exact (hij rfl).elim
      · intro hij
        change ((coin q hq).prod (coins q hq n)).expect (fun p =>
          (if p.1 then (1 : ℝ) else 0) * (if p.2 j then (1 : ℝ) else 0)) = _
        have he := FiniteLaw.expect_prod_mul (coin q hq) (coins q hq n)
          (fun b => if b then (1 : ℝ) else 0) (fun b => if b j then (1 : ℝ) else 0)
        rw [he, expect_coins_one, expect_coin]
        simp [pow_two]
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        change ((coin q hq).prod (coins q hq n)).expect (fun p =>
          (if p.2 i then (1 : ℝ) else 0) * (if p.1 then (1 : ℝ) else 0)) = _
        rw [FiniteLaw.expect_prod]
        have he (a : Bool) := FiniteLaw.expect_mul_const (coins q hq n)
          (fun b => if b i then (1 : ℝ) else 0) (if a then (1 : ℝ) else 0)
        simp_rw [he, expect_coins_one]
        rw [expect_coin]
        simp [pow_two]
      · intro hij
        change ((coin q hq).prod (coins q hq n)).expect (fun p =>
          (if p.2 i then (1 : ℝ) else 0) * (if p.2 j then (1 : ℝ) else 0)) = _
        rw [FiniteLaw.expect_prod]
        simp_rw [ih i j (fun h => hij (congrArg Fin.succ h))]
        exact FiniteLaw.expect_const _ _

/-- Mutual independence of the entire coin family, not merely pairwise
independence: arbitrary one-coordinate real observables factor exactly. -/
theorem expect_coins_product (q : ℝ≥0) (hq : q ≤ 1) (n : ℕ)
    (f : Fin n → Bool → ℝ) :
    (coins q hq n).expect (fun b => ∏ i, f i (b i)) =
      ∏ i, (coin q hq).expect (f i) := by
  induction n with
  | zero => simp [coins]
  | succ n ih =>
    rw [coins, FiniteLaw.expect_map]
    change ((coin q hq).prod (coins q hq n)).expect
      (fun p => ∏ i, f i (Fin.cases p.1 p.2 i)) = _
    simp only [Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
    have he := FiniteLaw.expect_prod_mul (coin q hq) (coins q hq n)
      (f 0) (fun b => ∏ i, f i.succ (b i))
    rw [he, ih (fun i => f i.succ)]

/-- Independent pair coins on an arbitrary finite identity type. -/
def identityCoins [Fintype I] (q : ℝ≥0) (hq : q ≤ 1) : FiniteLaw (I → Bool) :=
  (coins q hq (Fintype.card I)).map (fun b i => b (Fintype.equivFin I i))

theorem expect_identityCoins_one [Fintype I] (q : ℝ≥0) (hq : q ≤ 1) (i : I) :
    (identityCoins (I := I) q hq).expect (fun b => if b i then (1 : ℝ) else 0) = q := by
  rw [identityCoins, FiniteLaw.expect_map]
  exact expect_coins_one q hq _ _

theorem expect_identityCoins_two [Fintype I] (q : ℝ≥0) (hq : q ≤ 1)
    (i j : I) (hij : i ≠ j) :
    (identityCoins (I := I) q hq).expect (fun b =>
      (if b i then (1 : ℝ) else 0) * (if b j then (1 : ℝ) else 0)) =
      (q : ℝ) ^ 2 := by
  rw [identityCoins, FiniteLaw.expect_map]
  exact expect_coins_two q hq _ _ _ (fun h => hij ((Fintype.equivFin I).injective h))

theorem expect_identityCoins_product [Fintype I] (q : ℝ≥0) (hq : q ≤ 1)
    (f : I → Bool → ℝ) :
    (identityCoins (I := I) q hq).expect (fun b => ∏ i, f i (b i)) =
      ∏ i, (coin q hq).expect (f i) := by
  rw [identityCoins, FiniteLaw.expect_map]
  change (coins q hq (Fintype.card I)).expect
    (fun b => ∏ i, f i (b (Fintype.equivFin I i))) = _
  have he (b : Fin (Fintype.card I) → Bool) :
      (∏ i : I, f i (b (Fintype.equivFin I i))) =
        ∏ j : Fin (Fintype.card I), f ((Fintype.equivFin I).symm j) (b j) := by
    simpa only [Equiv.symm_apply_apply] using
      (Fintype.equivFin I).prod_comp
        (fun j => f ((Fintype.equivFin I).symm j) (b j))
  simp_rw [he]
  rw [expect_coins_product]
  exact (Fintype.equivFin I).symm.prod_comp (fun i => (coin q hq).expect (f i))

theorem expect_sum (p : FiniteLaw β) (s : Finset I) (f : I → β → ℝ) :
    p.expect (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, p.expect (f i) := by
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Complete-pair output for fixed child lists. No matching or endpoint
disjointness filter is applied. -/
def output (L R : OccurrenceList α) (value : α → α → β)
    (accept : α → α → Prop) (b : L.ID × R.ID → Bool) : OccurrenceList β :=
  listOfFinset (Finset.univ.filter (fun ij =>
    accept (L.value ij.1) (R.value ij.2) ∧ b ij = true))
    (fun ij => value (L.value ij.1) (R.value ij.2))

def pairLaw (q : ℝ≥0) (hq : q ≤ 1) (L R : OccurrenceList α)
    (value : α → α → β) (accept : α → α → Prop) : RandomList β :=
  (identityCoins (I := L.ID × R.ID) q hq).map (output L R value accept)

theorem count_output (L R : OccurrenceList α) (value : α → α → β)
    (accept : α → α → Prop) (b : L.ID × R.ID → Bool) (z : β) :
    ((output L R value accept b).count z : ℝ) =
      ∑ ij : L.ID × R.ID,
        (if accept (L.value ij.1) (R.value ij.2) ∧
          value (L.value ij.1) (R.value ij.2) = z then (1 : ℝ) else 0) *
        (if b ij then (1 : ℝ) else 0) := by
  rw [output, count_listOfFinset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ij _
  by_cases ha : accept (L.value ij.1) (R.value ij.2) <;>
    by_cases hv : value (L.value ij.1) (R.value ij.2) = z <;>
    cases b ij <;> simp [ha, hv]

theorem firstMoment_pairLaw (q : ℝ≥0) (hq : q ≤ 1)
    (L R : OccurrenceList α) (value : α → α → β)
    (accept : α → α → Prop) (z : β) :
    firstMoment (pairLaw q hq L R value accept) z =
      (q : ℝ) * ∑ ij : L.ID × R.ID,
        if accept (L.value ij.1) (R.value ij.2) ∧
          value (L.value ij.1) (R.value ij.2) = z then (1 : ℝ) else 0 := by
  rw [firstMoment, pairLaw, FiniteLaw.expect_map]
  change (identityCoins q hq).expect (fun b =>
    ((output L R value accept b).count z : ℝ)) = _
  simp_rw [count_output]
  rw [expect_sum]
  simp_rw [FiniteLaw.expect_const_mul, expect_identityCoins_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  ring

theorem pairCount_output (L R : OccurrenceList α) (value : α → α → β)
    (accept : α → α → Prop) (b : L.ID × R.ID → Bool) (z z' : β) :
    ((output L R value accept b).pairCount z z' : ℝ) =
      ∑ ij : L.ID × R.ID, ∑ kl : L.ID × R.ID,
        (if ij ≠ kl ∧ accept (L.value ij.1) (R.value ij.2) ∧
            accept (L.value kl.1) (R.value kl.2) ∧
            value (L.value ij.1) (R.value ij.2) = z ∧
            value (L.value kl.1) (R.value kl.2) = z'
          then (1 : ℝ) else 0) *
        ((if b ij then (1 : ℝ) else 0) * (if b kl then (1 : ℝ) else 0)) := by
  rw [output, pairCount_listOfFinset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Finset.sum_filter]
  by_cases hb : accept (L.value ij.1) (R.value ij.2) ∧ b ij = true
  · rw [ite_eq_left hb]
    apply Finset.sum_congr rfl
    intro kl _
    by_cases ha' : accept (L.value kl.1) (R.value kl.2) <;>
      by_cases hv : value (L.value ij.1) (R.value ij.2) = z <;>
      by_cases hv' : value (L.value kl.1) (R.value kl.2) = z' <;>
      by_cases he : ij = kl <;> cases b kl <;>
      simp_all
  · rw [ite_eq_right hb]
    symm
    apply Finset.sum_eq_zero
    intro kl _
    by_cases ha : accept (L.value ij.1) (R.value ij.2) <;>
      cases he : b ij <;> simp_all

theorem factorialMoment_pairLaw (q : ℝ≥0) (hq : q ≤ 1)
    (L R : OccurrenceList α) (value : α → α → β)
    (accept : α → α → Prop) (z z' : β) :
    factorialMoment (pairLaw q hq L R value accept) z z' =
      (q : ℝ) ^ 2 * ∑ ij : L.ID × R.ID, ∑ kl : L.ID × R.ID,
        if ij ≠ kl ∧ accept (L.value ij.1) (R.value ij.2) ∧
            accept (L.value kl.1) (R.value kl.2) ∧
            value (L.value ij.1) (R.value ij.2) = z ∧
            value (L.value kl.1) (R.value kl.2) = z'
          then (1 : ℝ) else 0 := by
  rw [factorialMoment, pairLaw, FiniteLaw.expect_map]
  change (identityCoins q hq).expect (fun b =>
    ((output L R value accept b).pairCount z z' : ℝ)) = _
  simp_rw [pairCount_output]
  rw [expect_sum]
  simp_rw [expect_sum, FiniteLaw.expect_const_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro kl _
  by_cases he : ij = kl
  · simp [he]
  · rw [expect_identityCoins_two q hq ij kl he]
    ring

/-- The common coset is sampled first. Each of its two child laws then has
private randomness; the pair coins are sampled only afterwards. -/
def mergeLaw {C : Type*} (cosets : FiniteLaw C)
    (left right : C → RandomList α) (q : ℝ≥0) (hq : q ≤ 1)
    (value : α → α → β) (accept : α → α → Prop) : RandomList β :=
  cosets.bind (fun a => ((left a).prod (right a)).bind
    (fun LR => pairLaw q hq LR.1 LR.2 value accept))

/-- Three disjoint ID cases, as an exact sum identity for every pair kernel. -/
theorem distinct_pair_sum [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : (I × J) → (I × J) → ℝ) :
    (∑ p : I × J, ∑ p' : I × J, if p ≠ p' then f p p' else 0) =
      (∑ p : I × J, ∑ p' : I × J,
        if p.1 ≠ p'.1 ∧ p.2 ≠ p'.2 then f p p' else 0) +
      (∑ p : I × J, ∑ p' : I × J,
        if p.1 = p'.1 ∧ p.2 ≠ p'.2 then f p p' else 0) +
      (∑ p : I × J, ∑ p' : I × J,
        if p.1 ≠ p'.1 ∧ p.2 = p'.2 then f p p' else 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p' _
  by_cases hi : p.1 = p'.1 <;> by_cases hj : p.2 = p'.2
  · have hp : p = p' := Prod.ext hi hj
    simp [hp]
  · have hp : p ≠ p' := fun h => hj (congrArg Prod.snd h)
    simp [hi, hj, hp]
  · have hp : p ≠ p' := fun h => hi (congrArg Prod.fst h)
    simp [hi, hj, hp]
  · have hp : p ≠ p' := fun h => hi (congrArg Prod.fst h)
    simp [hi, hj, hp]

/-- Finite regrouping by values. All repetitions retain their multiplicity. -/
theorem sum_by_values (ids : Finset I) (v : I → α) (s : Finset α)
    (hv : ∀ i ∈ ids, v i ∈ s) (f : α → ℝ) :
    (∑ i ∈ ids, f (v i)) =
      ∑ x ∈ s, (Geometry.fiberCount ids v x : ℝ) * f x := by
  simp_rw [Geometry.fiberCount_real, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ite_mul, one_mul, zero_mul]
  simp [hv i hi]

theorem weighted_count (L : OccurrenceList α) (s : Finset α)
    (hs : L.SupportedOn (s : Set α)) (f : α → ℝ) :
    (∑ i : L.ID, f (L.value i)) = ∑ x ∈ s, (L.count x : ℝ) * f x := by
  have h := sum_by_values Finset.univ L.value s (fun i _ => hs i) f
  simpa [Geometry.fiberCount, OccurrenceList.count, OccurrenceList.idsAt] using h

theorem weighted_pairCount (L : OccurrenceList α) (s : Finset α)
    (hs : L.SupportedOn (s : Set α)) (f : α → α → ℝ) :
    (∑ i : L.ID, ∑ j : L.ID, if i ≠ j then f (L.value i) (L.value j) else 0) =
      ∑ x ∈ s, ∑ y ∈ s, (L.pairCount x y : ℝ) * f x y := by
  have h := sum_by_values (Finset.univ.filter (fun ij : L.ID × L.ID => ij.1 ≠ ij.2))
    (fun ij => (L.value ij.1, L.value ij.2)) (s.product s)
    (fun ij _ => Finset.mem_product.mpr ⟨hs ij.1, hs ij.2⟩)
    (fun xy => f xy.1 xy.2)
  have hc (x y : α) : Geometry.fiberCount
      (Finset.univ.filter (fun ij : L.ID × L.ID => ij.1 ≠ ij.2))
      (fun ij => (L.value ij.1, L.value ij.2)) (x,y) = L.pairCount x y := by
    simp [Geometry.fiberCount, OccurrenceList.pairCount, OccurrenceList.distinctPairs,
      Finset.filter_filter]
  rw [Finset.sum_filter, Fintype.sum_prod_type] at h
  simp only [Geometry.fiberCount] at h hc
  have h' : (∑ i : L.ID, ∑ j : L.ID,
      if i ≠ j then f (L.value i) (L.value j) else 0) =
      ∑ xy ∈ s.product s, (L.pairCount xy.1 xy.2 : ℝ) * f xy.1 xy.2 := by
    simpa only [hc] using h
  exact h'.trans (Finset.sum_product' s s (fun x y => (L.pairCount x y : ℝ) * f x y))

theorem weighted_pair_kernel (L R : OccurrenceList α) (s t : Finset α)
    (hL : L.SupportedOn (s : Set α)) (hR : R.SupportedOn (t : Set α))
    (f : α → α → ℝ) :
    (∑ ij : L.ID × R.ID, f (L.value ij.1) (R.value ij.2)) =
      ∑ x ∈ s, ∑ y ∈ t, (L.count x : ℝ) * R.count y * f x y := by
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [weighted_count L s hL (fun x => ∑ j : R.ID, f x (R.value j))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [weighted_count R t hR (f x), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  ring

theorem firstMoment_fixed_children (p r : RandomList α) (s t : Finset α)
    (hp : ∀ L ∈ p.support, L.SupportedOn (s : Set α))
    (hr : ∀ R ∈ r.support, R.SupportedOn (t : Set α))
    (q : ℝ≥0) (hq : q ≤ 1) (value : α → α → β)
    (accept : α → α → Prop) (z : β) :
    firstMoment ((p.prod r).bind (fun LR => pairLaw q hq LR.1 LR.2 value accept)) z =
      (q : ℝ) * ∑ x ∈ s, ∑ y ∈ t,
        firstMoment p x * firstMoment r y *
          (if accept x y ∧ value x y = z then (1 : ℝ) else 0) := by
  rw [firstMoment, FiniteLaw.expect_bind]
  have he : ((p.prod r).expect (fun LR =>
      firstMoment (pairLaw q hq LR.1 LR.2 value accept) z)) =
      ((p.prod r).expect (fun LR => (q : ℝ) *
        ∑ x ∈ s, ∑ y ∈ t, (LR.1.count x : ℝ) * LR.2.count y *
          (if accept x y ∧ value x y = z then (1 : ℝ) else 0))) := by
    rw [FiniteLaw.expect_prod, FiniteLaw.expect_prod]
    apply p.expect_congr
    intro L hL
    apply r.expect_congr
    intro R hR
    rw [firstMoment_pairLaw]
    dsimp only
    rw [weighted_pair_kernel L R s t (hp L hL) (hr R hR)
      (fun x y => if accept x y ∧ value x y = z then (1 : ℝ) else 0)]
  change (p.prod r).expect (fun LR =>
    firstMoment (pairLaw q hq LR.1 LR.2 value accept) z) = _
  rw [he, FiniteLaw.expect_const_mul, expect_sum]
  simp_rw [expect_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [FiniteLaw.expect_mul_const]
  have hprod := FiniteLaw.expect_prod_mul p r
    (fun L => (L.count x : ℝ)) (fun R => (R.count y : ℝ))
  rw [hprod]
  rfl

theorem firstMoment_fixed_intensity (p r : RandomList α) (s t : Finset α)
    (A K : ℝ) (hp : MomentBounds p s A K) (hr : MomentBounds r t A K)
    (q : ℝ≥0) (hq : q ≤ 1) (value : α → α → β)
    (accept : α → α → Prop) (z : β) :
    firstMoment ((p.prod r).bind (fun LR => pairLaw q hq LR.1 LR.2 value accept)) z =
      (q : ℝ) * A ^ 2 *
        ∑ x ∈ s, ∑ y ∈ t, if accept x y ∧ value x y = z then (1 : ℝ) else 0 := by
  rw [firstMoment_fixed_children p r s t hp.supported hr.supported]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [hp.mean_eq x hx, hr.mean_eq y hy]
  ring

/-- Contribution using two different IDs from each child. -/
def fourKernel (L R : OccurrenceList α) (f : α → α → α → α → ℝ) : ℝ :=
  ∑ i : L.ID, ∑ i' : L.ID, if i ≠ i' then
    ∑ j : R.ID, ∑ j' : R.ID, if j ≠ j' then
      f (L.value i) (L.value i') (R.value j) (R.value j') else 0 else 0

/-- Shared left ID and two distinct right IDs. -/
def leftKernel (L R : OccurrenceList α) (f : α → α → α → ℝ) : ℝ :=
  ∑ i : L.ID, ∑ j : R.ID, ∑ j' : R.ID,
    if j ≠ j' then f (L.value i) (R.value j) (R.value j') else 0

/-- Two distinct left IDs and a shared right ID. -/
def rightKernel (L R : OccurrenceList α) (f : α → α → α → ℝ) : ℝ :=
  ∑ j : R.ID, ∑ i : L.ID, ∑ i' : L.ID,
    if i ≠ i' then f (L.value i) (L.value i') (R.value j) else 0

theorem fourKernel_eq (L R : OccurrenceList α) (s t : Finset α)
    (hL : L.SupportedOn (s : Set α)) (hR : R.SupportedOn (t : Set α))
    (f : α → α → α → α → ℝ) :
    fourKernel L R f = ∑ x ∈ s, ∑ x' ∈ s, ∑ y ∈ t, ∑ y' ∈ t,
      (L.pairCount x x' : ℝ) * R.pairCount y y' * f x x' y y' := by
  unfold fourKernel
  rw [weighted_pairCount L s hL
    (fun x x' => ∑ j : R.ID, ∑ j' : R.ID,
      if j ≠ j' then f x x' (R.value j) (R.value j') else 0)]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro x' hx'
  rw [weighted_pairCount R t hR (f x x'), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' hy'
  ring

theorem leftKernel_eq (L R : OccurrenceList α) (s t : Finset α)
    (hL : L.SupportedOn (s : Set α)) (hR : R.SupportedOn (t : Set α))
    (f : α → α → α → ℝ) :
    leftKernel L R f = ∑ x ∈ s, ∑ y ∈ t, ∑ y' ∈ t,
      (L.count x : ℝ) * R.pairCount y y' * f x y y' := by
  unfold leftKernel
  rw [weighted_count L s hL (fun x =>
    ∑ j : R.ID, ∑ j' : R.ID, if j ≠ j' then f x (R.value j) (R.value j') else 0)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [weighted_pairCount R t hR (f x), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' hy'
  ring

theorem rightKernel_eq (L R : OccurrenceList α) (s t : Finset α)
    (hL : L.SupportedOn (s : Set α)) (hR : R.SupportedOn (t : Set α))
    (f : α → α → α → ℝ) :
    rightKernel L R f = ∑ y ∈ t, ∑ x ∈ s, ∑ x' ∈ s,
      (L.pairCount x x' : ℝ) * R.count y * f x x' y := by
  unfold rightKernel
  rw [weighted_count R t hR (fun y =>
    ∑ i : L.ID, ∑ i' : L.ID, if i ≠ i' then f (L.value i) (L.value i') y else 0)]
  apply Finset.sum_congr rfl
  intro y hy
  rw [weighted_pairCount L s hL (fun x x' => f x x' y), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x' hx'
  ring

theorem distinctKernel_eq (L R : OccurrenceList α)
    (f : α → α → α → α → ℝ) :
    (∑ p : L.ID × R.ID, ∑ p' : L.ID × R.ID, if p ≠ p' then
      f (L.value p.1) (L.value p'.1) (R.value p.2) (R.value p'.2) else 0) =
      fourKernel L R f + leftKernel L R (fun x y y' => f x x y y') +
        rightKernel L R (fun x x' y => f x x' y y) := by
  refine (distinct_pair_sum (fun p p' : L.ID × R.ID =>
    f (L.value p.1) (L.value p'.1) (R.value p.2) (R.value p'.2))).trans ?_
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · simp only [Fintype.sum_prod_type]
      unfold fourKernel
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i' hi'
      by_cases he : i = i'
      · simp [he]
      · simp [he]
    · simp only [Fintype.sum_prod_type]
      unfold leftKernel
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j' hj'
      by_cases he : j = j'
      · simp [he]
      · simp [he]
  · simp only [Fintype.sum_prod_type]
    unfold rightKernel
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro i' hi'
    by_cases he : i = i'
    · simp [he]
    · simp [he]

/-- Full value-level factorial recursion, with all three child-ID classes. -/
theorem factorialMoment_pairLaw_cases (q : ℝ≥0) (hq : q ≤ 1)
    (L R : OccurrenceList α) (value : α → α → β)
    (accept : α → α → Prop) (z z' : β) :
    let k := fun x y w => if accept x y ∧ value x y = w then (1 : ℝ) else 0
    factorialMoment (pairLaw q hq L R value accept) z z' = (q : ℝ) ^ 2 *
      (fourKernel L R (fun x x' y y' => k x y z * k x' y' z') +
        leftKernel L R (fun x y y' => k x y z * k x y' z') +
        rightKernel L R (fun x x' y => k x y z * k x' y z')) := by
  dsimp only
  rw [factorialMoment_pairLaw]
  congr 1
  rw [← distinctKernel_eq]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro p' hp'
  by_cases he : p = p' <;>
    by_cases h : accept (L.value p.1) (R.value p.2) <;>
    by_cases h' : accept (L.value p'.1) (R.value p'.2) <;>
    by_cases hv : value (L.value p.1) (R.value p.2) = z <;>
    by_cases hv' : value (L.value p'.1) (R.value p'.2) = z' <;>
    simp [he, h, h', hv, hv']

theorem expect_fourKernel (p r : RandomList α) (s t : Finset α)
    (hp : ∀ L ∈ p.support, L.SupportedOn (s : Set α))
    (hr : ∀ R ∈ r.support, R.SupportedOn (t : Set α))
    (f : α → α → α → α → ℝ) :
    (p.prod r).expect (fun LR => fourKernel LR.1 LR.2 f) =
      ∑ x ∈ s, ∑ x' ∈ s, ∑ y ∈ t, ∑ y' ∈ t,
        factorialMoment p x x' * factorialMoment r y y' * f x x' y y' := by
  calc
    _ = (p.prod r).expect (fun LR => ∑ x ∈ s, ∑ x' ∈ s, ∑ y ∈ t, ∑ y' ∈ t,
        (LR.1.pairCount x x' : ℝ) * LR.2.pairCount y y' * f x x' y y') := by
      rw [FiniteLaw.expect_prod, FiniteLaw.expect_prod]
      apply p.expect_congr
      intro L hL
      apply r.expect_congr
      intro R hR
      exact fourKernel_eq L R s t (hp L hL) (hr R hR) f
    _ = _ := by
      simp_rw [expect_sum]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro x' hx'
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro y' hy'
      rw [FiniteLaw.expect_mul_const]
      have he := FiniteLaw.expect_prod_mul p r
        (fun L => (L.pairCount x x' : ℝ)) (fun R => (R.pairCount y y' : ℝ))
      rw [he]
      rfl

theorem expect_leftKernel (p r : RandomList α) (s t : Finset α)
    (hp : ∀ L ∈ p.support, L.SupportedOn (s : Set α))
    (hr : ∀ R ∈ r.support, R.SupportedOn (t : Set α))
    (f : α → α → α → ℝ) :
    (p.prod r).expect (fun LR => leftKernel LR.1 LR.2 f) =
      ∑ x ∈ s, ∑ y ∈ t, ∑ y' ∈ t,
        firstMoment p x * factorialMoment r y y' * f x y y' := by
  calc
    _ = (p.prod r).expect (fun LR => ∑ x ∈ s, ∑ y ∈ t, ∑ y' ∈ t,
        (LR.1.count x : ℝ) * LR.2.pairCount y y' * f x y y') := by
      rw [FiniteLaw.expect_prod, FiniteLaw.expect_prod]
      apply p.expect_congr
      intro L hL
      apply r.expect_congr
      intro R hR
      exact leftKernel_eq L R s t (hp L hL) (hr R hR) f
    _ = _ := by
      simp_rw [expect_sum]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro y' hy'
      rw [FiniteLaw.expect_mul_const]
      have he := FiniteLaw.expect_prod_mul p r
        (fun L => (L.count x : ℝ)) (fun R => (R.pairCount y y' : ℝ))
      rw [he]
      rfl

theorem expect_rightKernel (p r : RandomList α) (s t : Finset α)
    (hp : ∀ L ∈ p.support, L.SupportedOn (s : Set α))
    (hr : ∀ R ∈ r.support, R.SupportedOn (t : Set α))
    (f : α → α → α → ℝ) :
    (p.prod r).expect (fun LR => rightKernel LR.1 LR.2 f) =
      ∑ y ∈ t, ∑ x ∈ s, ∑ x' ∈ s,
        factorialMoment p x x' * firstMoment r y * f x x' y := by
  calc
    _ = (p.prod r).expect (fun LR => ∑ y ∈ t, ∑ x ∈ s, ∑ x' ∈ s,
        (LR.1.pairCount x x' : ℝ) * LR.2.count y * f x x' y) := by
      rw [FiniteLaw.expect_prod, FiniteLaw.expect_prod]
      apply p.expect_congr
      intro L hL
      apply r.expect_congr
      intro R hR
      exact rightKernel_eq L R s t (hp L hL) (hr R hR) f
    _ = _ := by
      simp_rw [expect_sum]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro x' hx'
      rw [FiniteLaw.expect_mul_const]
      have he := FiniteLaw.expect_prod_mul p r
        (fun L => (L.pairCount x x' : ℝ)) (fun R => (R.count y : ℝ))
      rw [he]
      rfl

theorem expect_fourKernel_le (p r : RandomList α) (s t : Finset α) (A K : ℝ)
    (hp : MomentBounds p s A K) (hr : MomentBounds r t A K)
    (f : α → α → α → α → ℝ) (hf : ∀ x x' y y', 0 ≤ f x x' y y') :
    (p.prod r).expect (fun LR => fourKernel LR.1 LR.2 f) ≤
      K ^ 2 * A ^ 4 * (∑ x ∈ s, ∑ x' ∈ s, ∑ y ∈ t, ∑ y' ∈ t, f x x' y y') := by
  rw [expect_fourKernel p r s t hp.supported hr.supported]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro x' hx'
  apply Finset.sum_le_sum
  intro y hy
  apply Finset.sum_le_sum
  intro y' hy'
  have he := mul_le_mul (hp.factorial_le x hx x' hx') (hr.factorial_le y hy y' hy')
    (factorialMoment_nonneg r y y') (mul_nonneg (by linarith [hp.factor_one_le]) (sq_nonneg A))
  calc
    _ ≤ (K * A ^ 2) * (K * A ^ 2) * f x x' y y' :=
      mul_le_mul_of_nonneg_right he (hf x x' y y')
    _ = _ := by ring

theorem expect_leftKernel_le (p r : RandomList α) (s t : Finset α) (A K : ℝ)
    (hp : MomentBounds p s A K) (hr : MomentBounds r t A K)
    (f : α → α → α → ℝ) (hf : ∀ x y y', 0 ≤ f x y y') :
    (p.prod r).expect (fun LR => leftKernel LR.1 LR.2 f) ≤
      K * A ^ 3 * (∑ x ∈ s, ∑ y ∈ t, ∑ y' ∈ t, f x y y') := by
  rw [expect_leftKernel p r s t hp.supported hr.supported]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  apply Finset.sum_le_sum
  intro y' hy'
  rw [hp.mean_eq x hx]
  calc
    _ ≤ A * (K * A ^ 2) * f x y y' :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hr.factorial_le y hy y' hy') hp.intensity_nonneg)
        (hf x y y')
    _ = _ := by ring

theorem expect_rightKernel_le (p r : RandomList α) (s t : Finset α) (A K : ℝ)
    (hp : MomentBounds p s A K) (hr : MomentBounds r t A K)
    (f : α → α → α → ℝ) (hf : ∀ x x' y, 0 ≤ f x x' y) :
    (p.prod r).expect (fun LR => rightKernel LR.1 LR.2 f) ≤
      K * A ^ 3 * (∑ y ∈ t, ∑ x ∈ s, ∑ x' ∈ s, f x x' y) := by
  rw [expect_rightKernel p r s t hp.supported hr.supported]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro x' hx'
  rw [hr.mean_eq y hy]
  calc
    _ ≤ (K * A ^ 2) * A * f x x' y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hp.factorial_le x hx x' hx') hp.intensity_nonneg)
        (hf x x' y)
    _ = _ := by ring

def kernel (value : α → α → β) (accept : α → α → Prop) (z : β)
    (x y : α) : ℝ := if accept x y ∧ value x y = z then 1 else 0

def mass (s t : Finset α) (k : α → α → ℝ) : ℝ := ∑ x ∈ s, ∑ y ∈ t, k x y

theorem kernel_nonneg (value : α → α → β) (accept : α → α → Prop)
    (z : β) (x y : α) : 0 ≤ kernel value accept z x y := by
  unfold kernel
  split_ifs <;> norm_num

theorem sum_kernel_le_one (s : Finset α) (v : α → β) (hv : Function.Injective v)
    (a : α → Prop) (z : β) :
    (∑ x ∈ s, if a x ∧ v x = z then (1 : ℝ) else 0) ≤ 1 := by
  by_cases hex : ∃ x ∈ s, a x ∧ v x = z
  · obtain ⟨x, hx, ha, hz⟩ := hex
    rw [Finset.sum_eq_single x]
    · simp [ha, hz]
    · intro y hy hxy
      have he : v y ≠ z := fun he => hxy (hv (he.trans hz.symm))
      simp [he]
    · simp [hx]
  · have he : ∀ x ∈ s, ¬ (a x ∧ v x = z) := by simpa using hex
    have hz : (∑ x ∈ s, if a x ∧ v x = z then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun x hx => by simp [he x hx])
    rw [hz]
    norm_num

theorem four_mass (s t : Finset α) (k k' : α → α → ℝ) :
    (∑ x ∈ s, ∑ x' ∈ s, ∑ y ∈ t, ∑ y' ∈ t, k x y * k' x' y') =
      mass s t k * mass s t k' := by
  unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x' hx'
  simp only [Finset.mul_sum]

theorem left_mass_le (s t : Finset α) (k k' : α → α → ℝ)
    (hk : ∀ x y, 0 ≤ k x y) (hk' : ∀ x, (∑ y' ∈ t, k' x y') ≤ 1) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ y' ∈ t, k x y * k' x y') ≤ mass s t k := by
  unfold mass
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  rw [← Finset.mul_sum]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hk' x) (hk x y)

theorem right_mass_le (s t : Finset α) (k k' : α → α → ℝ)
    (hk : ∀ x y, 0 ≤ k x y) (hk' : ∀ y, (∑ x' ∈ s, k' x' y) ≤ 1) :
    (∑ y ∈ t, ∑ x ∈ s, ∑ x' ∈ s, k x y * k' x' y) ≤ mass s t k := by
  unfold mass
  rw [Finset.sum_comm (s := s) (t := t)]
  apply Finset.sum_le_sum
  intro y hy
  apply Finset.sum_le_sum
  intro x hx
  rw [← Finset.mul_sum]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hk' y) (hk x y)

/-- One fixed coset: the bound is derived from the actual full-pair law and
input occurrence moments. The only combinatorial hypotheses say that an
output and one endpoint determine the other endpoint. -/
theorem factorialMoment_fixed_le (p r : RandomList α) (s t : Finset α) (A K : ℝ)
    (hp : MomentBounds p s A K) (hr : MomentBounds r t A K)
    (q : ℝ≥0) (hq : q ≤ 1) (value : α → α → β)
    (accept : α → α → Prop)
    (hleft : ∀ y, Function.Injective (fun x => value x y))
    (hright : ∀ x, Function.Injective (value x)) (z z' : β) :
    factorialMoment ((p.prod r).bind (fun LR => pairLaw q hq LR.1 LR.2 value accept)) z z' ≤
      (q : ℝ) ^ 2 * (K ^ 2 * A ^ 4 *
        (mass s t (kernel value accept z) * mass s t (kernel value accept z')) +
        2 * K * A ^ 3 * mass s t (kernel value accept z)) := by
  let k := kernel value accept z
  let k' := kernel value accept z'
  have hk : ∀ x y, 0 ≤ k x y := kernel_nonneg value accept z
  have hk' : ∀ x y, 0 ≤ k' x y := kernel_nonneg value accept z'
  have hfour := expect_fourKernel_le p r s t A K hp hr
    (fun x x' y y' => k x y * k' x' y') (fun x x' y y' => mul_nonneg (hk x y) (hk' x' y'))
  rw [four_mass] at hfour
  have hleft' := expect_leftKernel_le p r s t A K hp hr
    (fun x y y' => k x y * k' x y') (fun x y y' => mul_nonneg (hk x y) (hk' x y'))
  have hright' := expect_rightKernel_le p r s t A K hp hr
    (fun x x' y => k x y * k' x' y) (fun x x' y => mul_nonneg (hk x y) (hk' x' y))
  have hK : 0 ≤ K := by linarith [hp.factor_one_le]
  have hKA : 0 ≤ K * A ^ 3 := mul_nonneg hK (pow_nonneg hp.intensity_nonneg _)
  have hl := left_mass_le s t k k' hk
    (fun x => sum_kernel_le_one t (value x) (hright x) (accept x) z')
  have hrr := right_mass_le s t k k' hk
    (fun y => sum_kernel_le_one s (fun x => value x y) (hleft y) (fun x => accept x y) z')
  have hl' := hleft'.trans (mul_le_mul_of_nonneg_left hl hKA)
  have hrr' := hright'.trans (mul_le_mul_of_nonneg_left hrr hKA)
  rw [factorialMoment, FiniteLaw.expect_bind]
  have he (LR : OccurrenceList α × OccurrenceList α) :=
    factorialMoment_pairLaw_cases q hq LR.1 LR.2 value accept z z'
  change (p.prod r).expect
    (fun LR => factorialMoment (pairLaw q hq LR.1 LR.2 value accept) z z') ≤ _
  simp_rw [he]
  change (p.prod r).expect (fun LR => (q : ℝ) ^ 2 *
    (fourKernel LR.1 LR.2 (fun x x' y y' => k x y * k' x' y') +
      leftKernel LR.1 LR.2 (fun x y y' => k x y * k' x y') +
      rightKernel LR.1 LR.2 (fun x x' y => k x y * k' x' y))) ≤ _
  rw [FiniteLaw.expect_const_mul, FiniteLaw.expect_add, FiniteLaw.expect_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (q : ℝ))
  dsimp only [k, k'] at hfour hl' hrr' ⊢
  linarith

/-- Averaging the actual conditional law. The inputs are geometric counts of
the explicit finite kernel, not assumptions on output moments. -/
theorem merge_moments {C : Type*} (cosets : FiniteLaw C)
    (left right : C → RandomList α) (s t : C → Finset α) (A K μ Θ : ℝ)
    (hp : ∀ a, MomentBounds (left a) (s a) A K)
    (hr : ∀ a, MomentBounds (right a) (t a) A K)
    (q : ℝ≥0) (hq : q ≤ 1) (value : α → α → β) (accept : α → α → Prop)
    (hleft : ∀ y, Function.Injective (fun x => value x y))
    (hright : ∀ x, Function.Injective (value x)) (z z' : β)
    (hmean : cosets.expect (fun a => mass (s a) (t a) (kernel value accept z)) = μ)
    (hmixed : cosets.expect (fun a =>
      mass (s a) (t a) (kernel value accept z) *
      mass (s a) (t a) (kernel value accept z')) ≤ (1 + Θ) * μ ^ 2) :
    firstMoment (mergeLaw cosets left right q hq value accept) z = (q : ℝ) * A ^ 2 * μ ∧
    factorialMoment (mergeLaw cosets left right q hq value accept) z z' ≤
      (q : ℝ) ^ 2 * (K ^ 2 * A ^ 4 * ((1 + Θ) * μ ^ 2) + 2 * K * A ^ 3 * μ) := by
  have hA : 0 ≤ A := by
    obtain ⟨a, ha⟩ := cosets.pmf.support_nonempty
    exact (hp a).intensity_nonneg
  constructor
  · rw [firstMoment, mergeLaw, FiniteLaw.expect_bind]
    change cosets.expect (fun a =>
      firstMoment (((left a).prod (right a)).bind
        (fun LR => pairLaw q hq LR.1 LR.2 value accept)) z) = _
    simp_rw [firstMoment_fixed_intensity _ _ _ _ A K (hp _) (hr _)]
    rw [FiniteLaw.expect_const_mul]
    exact congrArg ((q : ℝ) * A ^ 2 * ·) hmean
  · rw [factorialMoment, mergeLaw, FiniteLaw.expect_bind]
    change cosets.expect (fun a =>
      factorialMoment (((left a).prod (right a)).bind
        (fun LR => pairLaw q hq LR.1 LR.2 value accept)) z z') ≤ _
    calc
      _ ≤ cosets.expect (fun a => (q : ℝ) ^ 2 *
          (K ^ 2 * A ^ 4 *
            (mass (s a) (t a) (kernel value accept z) *
              mass (s a) (t a) (kernel value accept z')) +
            2 * K * A ^ 3 * mass (s a) (t a) (kernel value accept z))) := by
        apply cosets.expect_mono
        intro a ha
        exact factorialMoment_fixed_le _ _ _ _ A K (hp a) (hr a) q hq
          value accept hleft hright z z'
      _ ≤ _ := by
        rw [FiniteLaw.expect_const_mul, FiniteLaw.expect_add]
        simp_rw [FiniteLaw.expect_const_mul]
        rw [hmean]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg (q : ℝ))
        have hh := mul_le_mul_of_nonneg_left hmixed
          (mul_nonneg (sq_nonneg K) (pow_nonneg hA 4))
        linarith

theorem merge_error_normalize {q A K μ Θ d : ℝ}
    (hA : 0 < A) (hμ : 0 < μ) (hK : 1 ≤ K)
    (hd : d = 2 / (A * μ)) :
    q ^ 2 * (K ^ 2 * A ^ 4 * ((1 + Θ) * μ ^ 2) + 2 * K * A ^ 3 * μ) ≤
      K ^ 2 * (1 + Θ + d) * (q * A ^ 2 * μ) ^ 2 := by
  rw [hd]
  field_simp
  nlinarith

section Grid

variable {n : ℕ}

/-- The prescribed child coset intersected with the actual half-open box. -/
def childSet (B : RationalBasis n) (δ R : ℚ) (a : Grid.GridQuotient B δ) :
    Finset (Grid.grid n δ) :=
  (Geometry.gridBoxPoints δ (fun _ => -R) (2 * R)).filter
    (fun x => Grid.classOf B δ x = a)

theorem mem_childSet (B : RationalBasis n) {δ R : ℚ} (hδ : 0 < δ)
    (a : Grid.GridQuotient B δ) (x : Grid.grid n δ) :
    x ∈ childSet B δ R a ↔ (x : Fin n → ℚ) ∈ cube R ∧ Grid.classOf B δ x = a := by
  rw [childSet, Finset.mem_filter, Geometry.mem_gridBoxPoints hδ]
  have he : -R + 2 * R = R := by ring
  simp only [Set.mem_Ico, cube, Set.mem_ofPred_eq, he]

def gridAccept {δ : ℚ} (R S : ℚ) (x y : Grid.grid n δ) : Prop :=
  ((x - y : Grid.grid n δ) : Fin n → ℚ) ∈ cube S ∧
    (fun i => ((x : Fin n → ℚ) i + y.val i) / 2) ∈ midpointCube R

theorem endpoints_mem_cube {R S : ℚ} (hSR : S ≤ R)
    {x y : Fin n → ℚ} (hd : x - y ∈ cube S)
    (hm : (fun i => (x i + y i) / 2) ∈ midpointCube R) :
    x ∈ cube R ∧ y ∈ cube R := by
  constructor <;> intro i <;> have hd' := hd i <;> have hm' := hm i
  · constructor <;> dsimp only [Pi.sub_apply] at hd' <;> linarith [hd'.1, hd'.2, hm'.1, hm'.2]
  · constructor <;> dsimp only [Pi.sub_apply] at hd' <;> linarith [hd'.1, hd'.2, hm'.1, hm'.2]

/-- Each representation is uniquely determined by its left endpoint, and
translation by `-z/2` is the midpoint bijection. This is a cardinal equality
with T06's already-published `boxCount`, with all half-open faces preserved. -/
theorem grid_mass_eq_boxCount (B : RationalBasis n) {δ R S : ℚ}
    (hδ : 0 < δ) (hSR : S ≤ R) (a c : Grid.GridQuotient B δ)
    (z : Grid.grid n δ) (hz : (z : Fin n → ℚ) ∈ cube S)
    (hclass : Grid.classOf B δ z = c) :
    mass (childSet B δ R a) (childSet B δ R (a - c))
      (kernel (fun x y : Grid.grid n δ => x - y) (gridAccept R S) z) =
        Geometry.boxCount B δ z.val R a := by
  let s := childSet B δ R a
  let t := childSet B δ R (a - c)
  let U := (Geometry.gridBoxPoints δ (fun i => z.val i / 2 - R / 2) R).filter
    (fun x => Grid.classOf B δ x = a)
  have hfiber (x : Grid.grid n δ) :
      x ∈ U ↔ x ∈ s ∧ x - z ∈ t ∧ gridAccept R S x (x - z) := by
    rw [Geometry.mem_boxCount_fiber B hδ, mem_childSet B hδ, mem_childSet B hδ]
    have hm : (fun i => (x.val i + (x - z).val i) / 2) =
        (fun i => x.val i - z.val i / 2) := by
      ext i
      change (x.val i + (x.val i - z.val i)) / 2 = _
      ring
    have hd : x - (x - z) = z := by abel
    simp only [gridAccept, hd, hz, true_and, hm]
    constructor
    · rintro ⟨hx, ha⟩
      have hc' : Grid.classOf B δ (x - z) = a - c := by
        rw [map_sub, ha, hclass]
      have hends := endpoints_mem_cube hSR (show x.val - (x-z).val ∈ cube S by
        simpa using hz) (by simpa only [hm] using hx)
      exact ⟨⟨hends.1, ha⟩, ⟨hends.2, hc'⟩, hx⟩
    · rintro ⟨⟨_, ha⟩, _, hx⟩
      exact ⟨hx, ha⟩
  have hsums (x : Grid.grid n δ) (hx : x ∈ s) :
      (∑ y ∈ t, kernel (fun x y : Grid.grid n δ => x - y) (gridAccept R S) z x y) =
        if x ∈ U then (1 : ℝ) else 0 := by
    by_cases hu : x ∈ U
    · rw [Finset.sum_eq_single (x - z)]
      · have h := (hfiber x).mp hu
        simp [kernel, h.2.2, show x - (x - z) = z by abel, hu]
      · intro y hy he
        have hd : x - y ≠ z := by
          intro hd
          apply he
          rw [← hd]
          abel
        simp [kernel, hd]
      · exact fun hy => (hy ((hfiber x).mp hu).2.1).elim
    · simp only [hu, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro y hy
      have hbad : ¬ (gridAccept R S x y ∧ x - y = z) := by
        rintro ⟨ha, hd⟩
        have he : y = x - z := by rw [← hd]; abel
        subst y
        exact hu ((hfiber x).mpr ⟨hx, hy, ha⟩)
      simp [kernel, hbad]
  unfold mass
  change (∑ x ∈ s, ∑ y ∈ t, _) = _
  rw [Finset.sum_congr rfl hsums]
  have hsub : U ⊆ s := fun x hx => ((hfiber x).mp hx).1
  rw [Finset.sum_boole]
  change (((s.filter (fun x => x ∈ U)).card : ℕ) : ℝ) = _
  have hfilter : s.filter (fun x => x ∈ U) = U := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hx => ⟨hsub hx, hx⟩⟩
  rw [hfilter]
  rfl

/-- The actual differencing reference process for a prescribed output coset.
`a` is uniform; the children are `a` and `a-c`. -/
def gridMergeLaw (B : RationalBasis n) (δ R S : ℚ)
    [Fintype (Grid.GridQuotient B δ)] (c : Grid.GridQuotient B δ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (q : ℝ≥0) (hq : q ≤ 1) : RandomList (Grid.grid n δ) :=
  mergeLaw (FiniteLaw.ofFintype (Grid.uniformPMF (Grid.GridQuotient B δ)))
    children (fun a => children (a-c)) q hq (fun x y => x-y) (gridAccept R S)

/-- Concrete pointwise merge moments with the actual T06 midpoint count.
No output-moment or midpoint-count premise remains. -/
theorem gridMerge_moments (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) {δ R S : ℚ}
    (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)]
    (m : ℕ) (hR : R = m * δ) (hRpos : 0 < R) (hSR : S ≤ R)
    (c : Grid.GridQuotient B δ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ)) (A K : ℝ)
    (hchildren : ∀ a, MomentBounds (children a) (childSet B δ R a) A K)
    (q : ℝ≥0) (hq : q ≤ 1) (z z' : Grid.grid n δ)
    (hz : z.val ∈ cube S) (hz' : z'.val ∈ cube S)
    (hc : Grid.classOf B δ z = c) (hc' : Grid.classOf B δ z' = c) :
    let μ := (R : ℝ) ^ n / covolume B
    firstMoment (gridMergeLaw B δ R S c children q hq) z = (q : ℝ) * A ^ 2 * μ ∧
    factorialMoment (gridMergeLaw B δ R S c children q hq) z z' ≤
      (q : ℝ) ^ 2 * (K ^ 2 * A ^ 4 * ((1 + Analysis.theta B R) * μ ^ 2) +
        2 * K * A ^ 3 * μ) := by
  let law := FiniteLaw.ofFintype (Grid.uniformPMF (Grid.GridQuotient B δ))
  have hmean : law.expect (fun a =>
      mass (childSet B δ R a) (childSet B δ R (a-c))
        (kernel (fun x y : Grid.grid n δ => x-y) (gridAccept R S) z)) =
        (R : ℝ) ^ n / covolume B := by
    simp_rw [grid_mass_eq_boxCount B hδ hSR _ c z hz hc]
    rw [FiniteLaw.expect_uniform _ (Grid.uniformPMF_apply _)]
    exact Geometry.finiteAverage_boxCount B hB hδ hgrid z.val m hR
  have hmix : law.expect (fun a =>
      mass (childSet B δ R a) (childSet B δ R (a-c))
        (kernel (fun x y : Grid.grid n δ => x-y) (gridAccept R S) z) *
      mass (childSet B δ R a) (childSet B δ R (a-c))
        (kernel (fun x y : Grid.grid n δ => x-y) (gridAccept R S) z')) ≤
      (1 + Analysis.theta B R) * ((R : ℝ) ^ n / covolume B) ^ 2 := by
    simp_rw [grid_mass_eq_boxCount B hδ hSR _ c z hz hc,
      grid_mass_eq_boxCount B hδ hSR _ c z' hz' hc']
    rw [FiniteLaw.expect_uniform _ (Grid.uniformPMF_apply _)]
    exact Geometry.finiteAverage_boxCount_mul_le_theta L6 B hB hδ hgrid
      z.val z'.val m hR hRpos
  exact merge_moments law children (fun a => children (a-c))
    (childSet B δ R) (fun a => childSet B δ R (a-c)) A K _ _
    hchildren (fun a => hchildren (a-c)) q hq (fun x y => x-y) (gridAccept R S)
    (fun y => sub_left_injective) (fun x => sub_right_injective) z z' hmean hmix

theorem gridMerge_factorial_le (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) {δ R S : ℚ}
    (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)]
    (m : ℕ) (hR : R = m * δ) (hRpos : 0 < R) (hSR : S ≤ R)
    (c : Grid.GridQuotient B δ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ)) (A K : ℝ)
    (hA : 0 < A)
    (hchildren : ∀ a, MomentBounds (children a) (childSet B δ R a) A K)
    (q : ℝ≥0) (hq : q ≤ 1) (z z' : Grid.grid n δ)
    (hz : z.val ∈ cube S) (hz' : z'.val ∈ cube S)
    (hc : Grid.classOf B δ z = c) (hc' : Grid.classOf B δ z' = c) :
    let μ := (R : ℝ) ^ n / covolume B
    factorialMoment (gridMergeLaw B δ R S c children q hq) z z' ≤
      K ^ 2 * (1 + Analysis.theta B R + 2 / (A * μ)) * ((q : ℝ) * A ^ 2 * μ) ^ 2 := by
  have hμ : 0 < (R : ℝ) ^ n / covolume B :=
    div_pos (pow_pos (by exact_mod_cast hRpos) _) (covolume_pos hB)
  exact (gridMerge_moments L6 B hB hδ hgrid m hR hRpos hSR c children A K
    hchildren q hq z z' hz hz' hc hc').2 |>.trans
    (merge_error_normalize hA hμ (hchildren c).factor_one_le rfl)

theorem grid_output_supported (B : RationalBasis n) {δ R S : ℚ} (hδ : 0 < δ)
    (a c : Grid.GridQuotient B δ) (L T : OccurrenceList (Grid.grid n δ))
    (hL : L.SupportedOn (childSet B δ R a : Set (Grid.grid n δ)))
    (hT : T.SupportedOn (childSet B δ R (a - c) : Set (Grid.grid n δ)))
    (b : L.ID × T.ID → Bool) :
    (output L T (fun x y => x-y) (gridAccept R S) b).SupportedOn
      (childSet B δ S c : Set (Grid.grid n δ)) := by
  apply listOfFinset_supported
  intro ij hij
  have ha := (Finset.mem_filter.mp hij).2.1
  have hl := (mem_childSet B hδ a (L.value ij.1)).mp (hL ij.1)
  have hr := (mem_childSet B hδ (a-c) (T.value ij.2)).mp (hT ij.2)
  apply (mem_childSet B hδ c _).mpr
  refine ⟨ha.1, ?_⟩
  rw [map_sub, hl.2, hr.2]
  abel

theorem gridMerge_supported (B : RationalBasis n) {δ R S : ℚ} (hδ : 0 < δ)
    [Fintype (Grid.GridQuotient B δ)] (c : Grid.GridQuotient B δ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (hchildren : ∀ a, ∀ L ∈ (children a).support,
      L.SupportedOn (childSet B δ R a : Set (Grid.grid n δ)))
    (q : ℝ≥0) (hq : q ≤ 1) :
    ∀ L ∈ (gridMergeLaw B δ R S c children q hq).support,
      L.SupportedOn (childSet B δ S c : Set (Grid.grid n δ)) := by
  intro L hL
  rcases (PMF.mem_support_bind_iff _ _ _).mp ((FiniteLaw.mem_support _ _).mp hL) with
    ⟨a, ha, hLR⟩
  rcases (PMF.mem_support_bind_iff _ _ _).mp hLR with ⟨⟨M,T⟩, hMT, hmap⟩
  have hMT' := (prod_mem_support (children a) (children (a-c)) M T).mp
    ((FiniteLaw.mem_support _ _).mpr hMT)
  rcases (PMF.mem_support_map_iff _ _ _).mp hmap with ⟨b, hb, rfl⟩
  exact grid_output_supported B hδ a c M T
    (hchildren a M hMT'.1) (hchildren (a-c) T hMT'.2) b

/-- Complete T10 invariant for an arbitrary admissible retention probability.
The input invariant is assumed only for the child family. -/
theorem gridMerge_momentBounds (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) {δ R S : ℚ}
    (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)]
    (m : ℕ) (hR : R = m * δ) (hRpos : 0 < R) (hSR : S ≤ R)
    (c : Grid.GridQuotient B δ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ)) (A K : ℝ)
    (hA : 0 < A)
    (hchildren : ∀ a, MomentBounds (children a) (childSet B δ R a) A K)
    (q : ℝ≥0) (hq : q ≤ 1) :
    let μ := (R : ℝ) ^ n / covolume B
    MomentBounds (gridMergeLaw B δ R S c children q hq) (childSet B δ S c)
      ((q : ℝ) * A ^ 2 * μ)
      (K ^ 2 * (1 + Analysis.theta B R + 2 / (A * μ))) := by
  have hμ : 0 < (R : ℝ) ^ n / covolume B :=
    div_pos (pow_pos (by exact_mod_cast hRpos) _) (covolume_pos hB)
  have hθ : 0 ≤ Analysis.theta B (R : ℝ) := Analysis.theta_nonneg B R
  have hK : 1 ≤ K ^ 2 := by nlinarith [(hchildren c).factor_one_le]
  refine ⟨gridMerge_supported B hδ c children (fun a => (hchildren a).supported) q hq,
    by positivity, ?_, ?_, ?_⟩
  · have hterm : 0 ≤ 2 / (A * ((R : ℝ) ^ n / covolume B)) := by positivity
    nlinarith
  · intro z hz
    obtain ⟨hz,hc⟩ := (mem_childSet B hδ c z).mp hz
    exact (gridMerge_moments L6 B hB hδ hgrid m hR hRpos hSR c children A K
      hchildren q hq z z hz hz hc hc).1
  · intro z hz z' hz'
    obtain ⟨hz,hc⟩ := (mem_childSet B hδ c z).mp hz
    obtain ⟨hz',hc'⟩ := (mem_childSet B hδ c z').mp hz'
    exact gridMerge_factorial_le L6 B hB hδ hgrid m hR hRpos hSR c children A K
      hA hchildren q hq z z' hz hz' hc hc'

/-- Paper intensity, with `R` denoting the radius of `cube R`. -/
def intensity (n : ℕ) (N D R : ℝ) : ℝ := N * D / (2 * R) ^ n

/-- Exact retention parameter; its unit-interval proof belongs to the caller's
parameter choice. This is a reference probability rather than a RAM draw. -/
def retention (n : ℕ) (N γ : ℝ) : ℝ := (2 / γ) ^ n / N

theorem intensity_pos (n : ℕ) {N D R : ℝ} (hN : 0 < N) (hD : 0 < D)
    (hR : 0 < R) : 0 < intensity n N D R := by
  unfold intensity
  positivity

theorem intensity_mul_mean (n : ℕ) {N D R : ℝ} (hD : D ≠ 0) (hR : R ≠ 0) :
    intensity n N D R * (R ^ n / D) = N / (2 : ℝ) ^ n := by
  unfold intensity
  rw [mul_pow]
  field_simp

theorem merge_intensity (n : ℕ) {N D R γ : ℝ}
    (hN : N ≠ 0) (hD : D ≠ 0) (hR : R ≠ 0) (hγ : γ ≠ 0) :
    retention n N γ * (intensity n N D R) ^ 2 * (R ^ n / D) =
      intensity n N D (γ * R) := by
  unfold retention intensity
  simp only [mul_pow, div_pow]
  field_simp

theorem collision_error (n : ℕ) {N D R : ℝ} (hN : N ≠ 0)
    (hD : D ≠ 0) (hR : R ≠ 0) :
    2 / (intensity n N D R * (R ^ n / D)) = (2 : ℝ) ^ (n + 1) / N := by
  rw [intensity_mul_mean n hD hR, pow_succ]
  field_simp

/-- Lemma 6.2 with the paper's actual intensity, retention parameter, output
radius and collision term. It is a complete invariant for each fixed coset. -/
theorem gridMerge_paper_momentBounds (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) {δ R γ : ℚ}
    (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)]
    (m : ℕ) (hR : R = m * δ) (hRpos : 0 < R)
    (hγpos : 0 < γ) (hγ : γ ≤ 1) (N K : ℝ) (hN : 0 < N)
    (c : Grid.GridQuotient B δ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (hchildren : ∀ a, MomentBounds (children a) (childSet B δ R a)
      (intensity n N (covolume B) R) K)
    (q : ℝ≥0) (hq : q ≤ 1) (hqeq : (q : ℝ) = retention n N γ) :
    MomentBounds (gridMergeLaw B δ R (γ * R) c children q hq)
      (childSet B δ (γ * R) c)
      (intensity n N (covolume B) ((γ : ℝ) * R))
      (K ^ 2 * (1 + Analysis.theta B R + (2 : ℝ) ^ (n + 1) / N)) := by
  have hD := covolume_pos hB
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hRpos
  have hγreal : (0 : ℝ) < γ := by exact_mod_cast hγpos
  have hS : γ * R ≤ R := by nlinarith
  have hi := gridMerge_momentBounds L6 B hB hδ hgrid m hR hRpos hS c children
    (intensity n N (covolume B) R) K (intensity_pos n hN hD hRreal) hchildren q hq
  dsimp only at hi
  have hmean := merge_intensity n hN.ne' hD.ne' hRreal.ne' hγreal.ne'
  rw [hqeq, hmean, collision_error n hN.ne' hD.ne' hRreal.ne'] at hi
  exact hi

end Grid

end LinftySVP.Moments.Merge
