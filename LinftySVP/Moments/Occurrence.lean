import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite lists with occurrence identities

An occurrence is a position, not a value. In particular, equal values at two
different positions contribute two ordered pairs to the diagonal factorial
count. The length belongs to the list itself and need not be fixed across
outcomes of a random experiment.

These are mathematical finite lists, not a RAM representation or a cost claim.
-/

noncomputable section

open scoped BigOperators
open scoped Classical

namespace LinftySVP.Moments

/-- A finite list whose unique occurrence IDs are `Fin length`. -/
structure OccurrenceList (α : Type*) where
  length : ℕ
  value : Fin length → α

namespace OccurrenceList

variable {α β : Type*}

/-- The position of an entry is its identity, even when values repeat. -/
abbrev ID (L : OccurrenceList α) := Fin L.length

def ofList (l : List α) : OccurrenceList α := ⟨l.length, l.get⟩

def toList (L : OccurrenceList α) : List α := List.ofFn L.value

@[simp] theorem toList_ofList (l : List α) : (ofList l).toList = l := by
  simp [toList, ofList]

/-- Change values without identifying any occurrence IDs. -/
def map (f : α → β) (L : OccurrenceList α) : OccurrenceList β :=
  ⟨L.length, f ∘ L.value⟩

/-- The finite fiber of a value, retaining every distinct ID. -/
def idsAt (L : OccurrenceList α) (x : α) : Finset (ID L) :=
  Finset.univ.filter (fun i => L.value i = x)

/-- `N_x`, as a natural number before any embedding into the reals. -/
def count (L : OccurrenceList α) (x : α) : ℕ := (L.idsAt x).card

/-- Ordered distinct-ID pairs. Values are allowed to agree. -/
def distinctPairs (L : OccurrenceList α) (x y : α) : Finset (ID L × ID L) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ L.value p.1 = x ∧ L.value p.2 = y)

def pairCount (L : OccurrenceList α) (x y : α) : ℕ :=
  (L.distinctPairs x y).card

@[simp] theorem mem_idsAt (L : OccurrenceList α) (x : α) (i : ID L) :
    i ∈ L.idsAt x ↔ L.value i = x := by simp [idsAt]

theorem count_eq_sum (L : OccurrenceList α) (x : α) :
    L.count x = ∑ i, if L.value i = x then 1 else 0 := by
  simp only [count, idsAt, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem pairCount_eq_sum (L : OccurrenceList α) (x y : α) :
    L.pairCount x y =
      ∑ i, ∑ j, if i ≠ j ∧ L.value i = x ∧ L.value j = y then 1 else 0 := by
  simp only [pairCount, distinctPairs, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type]

/-- Partition all ordered pairs into distinct-ID pairs and the true ID
diagonal. This identity uses only natural-number addition and multiplication. -/
theorem pairCount_add_diagonal (L : OccurrenceList α) (x y : α) :
    L.pairCount x y + (if x = y then L.count x else 0) = L.count x * L.count y := by
  have hsplit (i j : ID L) :
      (if i ≠ j ∧ L.value i = x ∧ L.value j = y then (1 : ℕ) else 0) +
        (if i = j then if L.value i = x ∧ L.value j = y then 1 else 0 else 0) =
      (if L.value i = x then 1 else 0) * (if L.value j = y then 1 else 0) := by
    by_cases hij : i = j <;> by_cases hx : L.value i = x <;>
      by_cases hy : L.value j = y <;> simp [hij, hx, hy]
  have hdiag :
      (∑ i : ID L, ∑ j : ID L,
        if i = j then if L.value i = x ∧ L.value j = y then (1 : ℕ) else 0 else 0) =
        if x = y then L.count x else 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hxy : x = y
    · simp [hxy, count_eq_sum]
    · have hz (i : ID L) : ¬(L.value i = x ∧ L.value i = y) := by
        rintro ⟨hx, hy⟩
        exact hxy (hx.symm.trans hy)
      simp [hxy, hz]
  rw [pairCount_eq_sum, ← hdiag, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, hsplit]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← count_eq_sum, ← count_eq_sum]

/-- A natural-number subtraction formula, justified by the pair partition. -/
theorem pairCount_eq_nat_sub (L : OccurrenceList α) (x y : α) :
    L.pairCount x y = L.count x * L.count y - if x = y then L.count x else 0 := by
  have h := L.pairCount_add_diagonal x y
  omega

/-- The real formula is obtained from the additive natural-number identity,
not by distributing a cast over truncated subtraction. -/
theorem pairCount_real (L : OccurrenceList α) (x y : α) :
    (L.pairCount x y : ℝ) =
      (L.count x : ℝ) * L.count y - if x = y then (L.count x : ℝ) else 0 := by
  have hcast : (L.pairCount x y : ℝ) +
      (if x = y then (L.count x : ℝ) else 0) = (L.count x : ℝ) * L.count y := by
    exact_mod_cast (L.pairCount_add_diagonal x y)
  linarith

/-- Lists related by a value-preserving ID equivalence have identical counts. -/
def Renaming (L M : OccurrenceList α) : Prop :=
  ∃ e : ID L ≃ ID M, ∀ i, M.value (e i) = L.value i

theorem Renaming.count_eq {L M : OccurrenceList α} (h : Renaming L M) (x : α) :
    L.count x = M.count x := by
  obtain ⟨e, he⟩ := h
  simp only [count_eq_sum]
  calc
    (∑ i, if L.value i = x then (1 : ℕ) else 0) =
        ∑ i, if M.value (e i) = x then 1 else 0 := by simp_rw [he]
    _ = _ := e.sum_comp (fun i => if M.value i = x then (1 : ℕ) else 0)

theorem Renaming.pairCount_eq {L M : OccurrenceList α} (h : Renaming L M) (x y : α) :
    L.pairCount x y = M.pairCount x y := by
  simp only [pairCount_eq_nat_sub, h.count_eq]

/-- Pointwise support, without assuming that the whole value type is finite. -/
def SupportedOn (L : OccurrenceList α) (s : Set α) : Prop := ∀ i, L.value i ∈ s

theorem count_eq_zero_of_not_mem {L : OccurrenceList α} {s : Set α}
    (h : L.SupportedOn s) {x : α} (hx : x ∉ s) : L.count x = 0 := by
  rw [count_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : L.value i ≠ x := by intro he; exact hx (he ▸ h i)
  simp [hi]

/-- Summing over values counts every occurrence once, even with repeats. -/
theorem sum_count_of_supported (L : OccurrenceList α) (s : Finset α)
    (h : L.SupportedOn (s : Set α)) : ∑ x ∈ s, L.count x = L.length := by
  simp_rw [count_eq_sum]
  rw [Finset.sum_comm]
  have hi (i : ID L) : L.value i ∈ s := h i
  simp [hi]

theorem Renaming.supportedOn_iff {L M : OccurrenceList α} (h : Renaming L M)
    (s : Set α) : L.SupportedOn s ↔ M.SupportedOn s := by
  obtain ⟨e, he⟩ := h
  constructor
  · intro hL j
    simpa only [← he, e.apply_symm_apply] using hL (e.symm j)
  · intro hM i
    simpa only [he] using hM (e i)

end OccurrenceList

end LinftySVP.Moments
