import LinftySVP.Moments.Occurrence
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite-support laws and occurrence moments

`FiniteLaw` is an actual PMF with a finite-support proof, on an arbitrary value
type. In particular `RandomList α` does not require `Fintype α`, a fixed list
length, or a fictitious finite type of all possible lists.

All expectations below are finite sums with real PMF weights. `bind` expresses
conditional sampling; `prod` expresses private independent randomness *after*
the parameters indexing the two laws have been fixed. These are reference
laws and do not supply free random instructions or resource certificates.
-/

noncomputable section

open scoped BigOperators ENNReal
open scoped Classical

namespace LinftySVP.Moments

/-- A finitely supported PMF, without a finiteness assumption on its ambient
type. The proof is part of the interface, not an implicit summability claim. -/
structure FiniteLaw (α : Type*) where
  pmf : PMF α
  finite_support : pmf.support.Finite

namespace FiniteLaw

variable {α β γ : Type*}

def support (p : FiniteLaw α) : Finset α := p.finite_support.toFinset

@[simp] theorem mem_support (p : FiniteLaw α) (a : α) :
    a ∈ p.support ↔ a ∈ p.pmf.support := Set.Finite.mem_toFinset _

theorem pmf_eq_zero_of_not_mem (p : FiniteLaw α) {a : α} (ha : a ∉ p.support) :
    p.pmf a = 0 := (p.pmf.apply_eq_zero_iff a).mpr (by simpa using ha)

/-- Expectation of any real observable is a finite weighted sum. -/
def expect (p : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ a ∈ p.support, (p.pmf a).toReal * f a

theorem expect_eq_tsum (p : FiniteLaw α) (f : α → ℝ) :
    p.expect f = ∑' a, (p.pmf a).toReal * f a := by
  symm
  apply tsum_eq_sum
  intro a ha
  simp [p.pmf_eq_zero_of_not_mem ha]

/-- Expectation depends only on the PMF, not the finite-support certificate. -/
theorem expect_eq_of_pmf_eq {p q : FiniteLaw α} (h : p.pmf = q.pmf) (f : α → ℝ) :
    p.expect f = q.expect f := by
  rw [p.expect_eq_tsum, q.expect_eq_tsum, h]

/-- Enlarge the finite sum to any explicit support bound. -/
theorem expect_eq_sum (p : FiniteLaw α) (f : α → ℝ) (s : Finset α)
    (hs : p.support ⊆ s) :
    p.expect f = ∑ a ∈ s, (p.pmf a).toReal * f a := by
  apply Finset.sum_subset hs
  intro a _ ha
  simp [p.pmf_eq_zero_of_not_mem ha]

theorem sum_weights (p : FiniteLaw α) : ∑ a ∈ p.support, (p.pmf a).toReal = 1 := by
  have h : ∑ a ∈ p.support, p.pmf a = 1 := by
    rw [← p.pmf.tsum_coe]
    symm
    exact tsum_eq_sum (fun a ha => p.pmf_eq_zero_of_not_mem ha)
  rw [← ENNReal.toReal_sum (fun a _ => p.pmf.apply_ne_top a), h]
  simp

theorem expect_congr (p : FiniteLaw α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a = g a) : p.expect f = p.expect g := by
  apply Finset.sum_congr rfl
  intro a ha
  rw [h a ha]

@[simp] theorem expect_const (p : FiniteLaw α) (c : ℝ) :
    p.expect (fun _ => c) = c := by
  simp only [expect, ← Finset.sum_mul, sum_weights, one_mul]

theorem expect_add (p : FiniteLaw α) (f g : α → ℝ) :
    p.expect (fun a => f a + g a) = p.expect f + p.expect g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (p : FiniteLaw α) (f g : α → ℝ) :
    p.expect (fun a => f a - g a) = p.expect f - p.expect g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul_const (p : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    p.expect (fun a => f a * c) = p.expect f * c := by
  simp only [expect, mul_assoc, Finset.sum_mul]

theorem expect_const_mul (p : FiniteLaw α) (c : ℝ) (f : α → ℝ) :
    p.expect (fun a => c * f a) = c * p.expect f := by
  simpa only [mul_comm] using p.expect_mul_const f c

theorem expect_nonneg (p : FiniteLaw α) {f : α → ℝ}
    (h : ∀ a ∈ p.support, 0 ≤ f a) : 0 ≤ p.expect f :=
  Finset.sum_nonneg (fun a ha => mul_nonneg ENNReal.toReal_nonneg (h a ha))

theorem expect_mono (p : FiniteLaw α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a ≤ g a) : p.expect f ≤ p.expect g :=
  Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg)

def pure (a : α) : FiniteLaw α :=
  ⟨PMF.pure a, by simp only [PMF.support_pure]; exact Set.finite_singleton a⟩

@[simp] theorem expect_pure (a : α) (f : α → ℝ) : (pure a).expect f = f a := by
  rw [expect_eq_tsum]
  simp only [pure, PMF.pure_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

/-- Wrap any PMF on a finite sample space. -/
def ofFintype [Fintype α] (p : PMF α) : FiniteLaw α := ⟨p, Set.toFinite _⟩

theorem expect_ofFintype [Fintype α] (p : PMF α) (f : α → ℝ) :
    (ofFintype p).expect f = ∑ a, (p a).toReal * f a := by
  rw [expect_eq_tsum, tsum_fintype]
  rfl

/-- Bridge to normalized finite averaging, accepting any already-published
uniform PMF instead of introducing another incompatible uniform distribution. -/
theorem expect_uniform [Fintype α] [Nonempty α] (p : PMF α)
    (hp : ∀ a, p a = (Fintype.card α : ENNReal)⁻¹) (f : α → ℝ) :
    (ofFintype p).expect f = (∑ a, f a) / Fintype.card α := by
  rw [expect_ofFintype]
  simp_rw [hp, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_comm]

def map (p : FiniteLaw α) (f : α → β) : FiniteLaw β :=
  ⟨p.pmf.map f, by rw [PMF.support_map]; exact p.finite_support.image f⟩

private theorem map_apply_real (p : FiniteLaw α) (f : α → β) (b : β) :
    ((p.map f).pmf b).toReal =
      ∑ a ∈ p.support, if b = f a then (p.pmf a).toReal else 0 := by
  have h : (p.pmf.map f) b = ∑ a ∈ p.support, if b = f a then p.pmf a else 0 := by
    rw [PMF.map_apply]
    apply tsum_eq_sum
    intro a ha
    simp [p.pmf_eq_zero_of_not_mem ha]
  change ((p.pmf.map f) b).toReal = _
  rw [h, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  · intro a _
    split_ifs <;> simp [p.pmf.apply_ne_top]

theorem expect_map (p : FiniteLaw α) (f : α → β) (g : β → ℝ) :
    (p.map f).expect g = p.expect (g ∘ f) := by
  unfold expect
  simp_rw [map_apply_real, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have hfa : f a ∈ (p.map f).support := by
    simpa only [mem_support, map, PMF.mem_support_map_iff] using
      (show ∃ a' ∈ p.pmf.support, f a' = f a from ⟨a, (mem_support p a).mp ha, rfl⟩)
  simp only [ite_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_ite_eq']
  simp [hfa]

/-- Conditional finite sampling. The kernel is finite for every input, but
only its values on the finite support of `p` contribute. -/
def bind (p : FiniteLaw α) (q : α → FiniteLaw β) : FiniteLaw β :=
  ⟨p.pmf.bind (fun a => (q a).pmf), by
    rw [PMF.support_bind]
    exact p.finite_support.biUnion (fun a _ => (q a).finite_support)⟩

private theorem bind_apply_real (p : FiniteLaw α) (q : α → FiniteLaw β) (b : β) :
    ((p.bind q).pmf b).toReal =
      ∑ a ∈ p.support, (p.pmf a).toReal * ((q a).pmf b).toReal := by
  have h : (p.pmf.bind (fun a => (q a).pmf)) b =
      ∑ a ∈ p.support, p.pmf a * (q a).pmf b := by
    rw [PMF.bind_apply]
    apply tsum_eq_sum
    intro a ha
    simp [p.pmf_eq_zero_of_not_mem ha]
  change ((p.pmf.bind (fun a => (q a).pmf)) b).toReal = _
  rw [h, ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top
    (p.pmf.apply_ne_top a) ((q a).pmf.apply_ne_top b))]
  simp only [ENNReal.toReal_mul]

theorem expect_bind (p : FiniteLaw α) (q : α → FiniteLaw β) (f : β → ℝ) :
    (p.bind q).expect f = p.expect (fun a => (q a).expect f) := by
  unfold expect
  simp_rw [bind_apply_real, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  change _ = (p.pmf a).toReal * (q a).expect f
  rw [show (q a).expect f =
      ∑ b ∈ (p.bind q).support, ((q a).pmf b).toReal * f b by
    apply expect_eq_sum
    intro b hb
    apply (mem_support _ _).mpr
    exact (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨a, (mem_support _ _).mp ha, (mem_support _ _).mp hb⟩]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Independent product of two fixed laws. For conditional independence,
instantiate this after fixing the shared conditioning parameter. -/
def prod (p : FiniteLaw α) (q : FiniteLaw β) : FiniteLaw (α × β) :=
  p.bind (fun a => q.map (Prod.mk a))

theorem expect_prod (p : FiniteLaw α) (q : FiniteLaw β) (f : α × β → ℝ) :
    (p.prod q).expect f = p.expect (fun a => q.expect (fun b => f (a, b))) := by
  rw [prod, expect_bind]
  simp_rw [expect_map]
  rfl

theorem expect_prod_mul (p : FiniteLaw α) (q : FiniteLaw β)
    (f : α → ℝ) (g : β → ℝ) :
    (p.prod q).expect (fun z => f z.1 * g z.2) = p.expect f * q.expect g := by
  rw [expect_prod]
  simp_rw [expect_const_mul]
  exact expect_mul_const _ _ _

/-- Expose the exact PMF, so independence is a distribution statement. -/
theorem prod_pmf_apply (p : FiniteLaw α) (q : FiniteLaw β) (a : α) (b : β) :
    (p.prod q).pmf (a, b) = p.pmf a * q.pmf b := by
  change (p.pmf.bind (fun a => q.pmf.map (Prod.mk a))) (a, b) = _
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [show (a, b) ≠ (a, b') by simp [Ne.symm hb']]
  · intro a' ha'
    have hz : (q.pmf.map (Prod.mk a')) (a, b) = 0 := by
      rw [PMF.map_apply]
      simp [show ∀ b', (a, b) ≠ (a', b') by intro b'; simp [Ne.symm ha']]
    rw [hz, mul_zero]

end FiniteLaw

/-- Finite-support laws of lists of possibly varying lengths. -/
abbrev RandomList (α : Type*) := FiniteLaw (OccurrenceList α)

def firstMoment {α : Type*} (p : RandomList α) (x : α) : ℝ :=
  p.expect (fun L => (L.count x : ℝ))

/-- `S(x,y)`, using the natural count of ordered distinct-ID pairs. -/
def factorialMoment {α : Type*} (p : RandomList α) (x y : α) : ℝ :=
  p.expect (fun L => (L.pairCount x y : ℝ))

def secondMoment {α : Type*} (p : RandomList α) (x y : α) : ℝ :=
  p.expect (fun L => (L.count x : ℝ) * L.count y)

variable {α C : Type*}

theorem firstMoment_nonneg (p : RandomList α) (x : α) : 0 ≤ firstMoment p x :=
  p.expect_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem factorialMoment_nonneg (p : RandomList α) (x y : α) :
    0 ≤ factorialMoment p x y := p.expect_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- The precise real subtraction formula requested by the factorial-moment
contract; subtraction occurs in `ℝ`, after the natural pair count is cast. -/
theorem factorialMoment_eq_expect (p : RandomList α) (x y : α) :
    factorialMoment p x y = p.expect (fun L =>
      (L.count x : ℝ) * L.count y - if x = y then (L.count x : ℝ) else 0) := by
  apply p.expect_congr
  intro L _
  exact L.pairCount_real x y

theorem factorialMoment_eq_second_sub (p : RandomList α) (x y : α) :
    factorialMoment p x y = secondMoment p x y - if x = y then firstMoment p x else 0 := by
  rw [factorialMoment_eq_expect, p.expect_sub]
  by_cases h : x = y <;> simp [h, firstMoment, secondMoment]

/-- Restore the ordinary mixed second moment, including the true ID diagonal. -/
theorem secondMoment_eq (p : RandomList α) (x y : α) :
    secondMoment p x y = factorialMoment p x y + if x = y then firstMoment p x else 0 := by
  rw [factorialMoment_eq_second_sub]
  ring

/-- Uniform intensity on an explicitly finite allowed set (e.g. a fixed
coset intersected with a box), with a multiplicative factorial-moment bound.
The support clause also rules out unexpected values outside that set. -/
structure MomentBounds (p : RandomList α) (s : Finset α) (A K : ℝ) : Prop where
  supported : ∀ L ∈ p.support, L.SupportedOn (s : Set α)
  intensity_nonneg : 0 ≤ A
  factor_one_le : 1 ≤ K
  mean_eq : ∀ x ∈ s, firstMoment p x = A
  factorial_le : ∀ x ∈ s, ∀ y ∈ s, factorialMoment p x y ≤ K * A ^ 2

/-- The same invariant for every explicitly conditioned coset. `label` is the
already chosen quotient/coset map; no second quotient representation is made. -/
def ConditionalMomentBounds (p : C → RandomList α) (label : α → C)
    (s : Finset α) (A K : ℝ) : Prop :=
  ∀ c, MomentBounds (p c) (s.filter (fun x => label x = c)) A K

theorem MomentBounds.mean_eq_zero_outside {p : RandomList α} {s : Finset α} {A K : ℝ}
    (h : MomentBounds p s A K) {x : α} (hx : x ∉ s) : firstMoment p x = 0 := by
  calc
    firstMoment p x = p.expect (fun _ => 0) := by
      apply p.expect_congr
      intro L hL
      rw [L.count_eq_zero_of_not_mem (h.supported L hL) hx, Nat.cast_zero]
    _ = 0 := p.expect_const 0

theorem MomentBounds.second_le {p : RandomList α} {s : Finset α} {A K : ℝ}
    (h : MomentBounds p s A K) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    secondMoment p x y ≤ K * A ^ 2 + if x = y then A else 0 := by
  rw [secondMoment_eq]
  have hm : (if x = y then firstMoment p x else 0) = if x = y then A else 0 := by
    rw [h.mean_eq x hx]
  rw [hm]
  linarith [h.factorial_le x hx y hy]

end LinftySVP.Moments
