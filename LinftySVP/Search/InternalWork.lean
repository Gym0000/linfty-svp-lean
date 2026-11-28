import LinftySVP.Search.PrefixTable
import LinftySVP.Search.PrefixTableCost
import LinftySVP.Search.Internal
import LinftySVP.Moments.Merge
import LinftySVP.Algorithm.Leaf
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.SpaceFromTime
import LinftySVP.Algorithm.Procedure
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Implementation.MachineRepresentation
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange

/-!
# Finite internal-pair retrieval and the ideal pair law

This client consumes T14's materialized packed-query interface.  Records carry
right occurrence IDs, and candidate reports carry ordered pairs of occurrence
IDs.  Repeated vector values remain distinct occurrences.  The resulting
traversal is a finite algorithm. `Geometry` additionally certifies the fixed
runtime geometric test and physical difference array; the outer traversal is
not yet a complete RAM process.

Coins are indexed by the original pair IDs.  A value-preserving equivalence of
retained identities relates the traversal to T12's output; equality of list
orders is neither needed nor asserted.
-/

noncomputable section

open scoped BigOperators Classical NNReal

namespace LinftySVP.Search.InternalWork

open Moments

variable {α β : Type*} {n : ℕ}

/-- The order-reversing complement of a three-category coordinate. -/
def complement (a : Fin 3) : Fin 3 := ⟨2 - a.val, by omega⟩

@[simp] theorem le_complement_iff (a b : Fin 3) :
    a ≤ complement b ↔ a.val + b.val ≤ 2 := by
  change a.val ≤ 2 - b.val ↔ _
  omega

/-- Pair compatibility of coordinate categories. -/
def Compatible (category : α → Fin n → Fin 3) (x y : α) : Prop :=
  ∀ k, (category x k).val + (category y k).val ≤ 2

/-- One materialized record per right-list position. -/
def occurrenceRecords (R : OccurrenceList α) (category : α → Fin n → Fin 3) :
    List (PrefixRecord R.ID 3 n) :=
  List.ofFn fun j => ⟨j, ClassVector.ofFn (category (R.value j))⟩

theorem occurrenceRecords_unique (R : OccurrenceList α)
    (category : α → Fin n → Fin 3) :
    ((occurrenceRecords R category).map PrefixRecord.id).Nodup := by
  simp only [occurrenceRecords, List.map_ofFn, List.nodup_ofFn]
  exact fun _ _ h => h

/-- Upper bounds supplied to T14's query for a fixed left occurrence. -/
def queryBounds (category : α → Fin n → Fin 3) (x : α) : ClassVector 3 n :=
  ClassVector.ofFn fun k => complement (category x k)

/-- Build this table once, then reuse it for all left occurrences. -/
def occurrenceTable (R : OccurrenceList α) (category : α → Fin n → Fin 3) :
    PackedQueryTree R.ID 3 n :=
  buildPackedRecordQueryTree (occurrenceRecords R category)

def queryIds (R : OccurrenceList α) (category : α → Fin n → Fin 3) (x : α) :
    List R.ID :=
  (occurrenceTable R category).query (queryBounds category x)

theorem queryIds_nodup (R : OccurrenceList α)
    (category : α → Fin n → Fin 3) (x : α) :
    (queryIds R category x).Nodup :=
  (packedQuery_correct _ _ (occurrenceRecords_unique R category)).1

theorem mem_queryIds (R : OccurrenceList α)
    (category : α → Fin n → Fin 3) (x : α) (j : R.ID) :
    j ∈ queryIds R category x ↔ Compatible category x (R.value j) := by
  rw [queryIds, occurrenceTable,
    (packedQuery_correct _ _ (occurrenceRecords_unique R category)).2]
  simp only [occurrenceRecords, List.mem_ofFn, exists_exists_eq_and,
    ClassVector.dominated_iff_forall, ClassVector.toFn_ofFn, queryBounds]
  constructor
  · rintro ⟨j', hj', h⟩
    subst j'
    intro k
    have hk := (le_complement_iff (category (R.value j) k) (category x k)).mp (h k)
    omega
  · intro h
    refine ⟨j, rfl, ?_⟩
    intro k
    apply (le_complement_iff _ _).mpr
    have hk := h k
    omega

/-- Candidate reports in the actual packed-query traversal order.  Each left
ID is visited once and each query reports unique right IDs. -/
def candidatePairIds (L R : OccurrenceList α) (category : α → Fin n → Fin 3) :
    List (L.ID × R.ID) :=
  let table := occurrenceTable R category
  (List.finRange L.length).flatMap fun i =>
    (table.query (queryBounds category (L.value i))).map fun j => (i, j)

theorem mem_candidatePairIds (L R : OccurrenceList α)
    (category : α → Fin n → Fin 3) (p : L.ID × R.ID) :
    p ∈ candidatePairIds L R category ↔ Compatible category (L.value p.1) (R.value p.2) := by
  change p ∈ (List.finRange L.length).flatMap (fun i =>
    (queryIds R category (L.value i)).map (fun j => (i, j))) ↔ _
  simp [List.mem_flatMap, mem_queryIds, Prod.ext_iff]

theorem candidatePairIds_nodup (L R : OccurrenceList α)
    (category : α → Fin n → Fin 3) :
    (candidatePairIds L R category).Nodup := by
  change ((List.finRange L.length).flatMap (fun i =>
    (queryIds R category (L.value i)).map (fun j => (i, j)))).Nodup
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact (queryIds_nodup R category (L.value i)).map (by
      intro a b h
      exact (Prod.mk.inj h).2)
  · apply (List.nodup_finRange L.length).pairwise_of_forall_ne
    intro i hi j hj hij
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hp
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hq
    exact hij (congrArg Prod.fst (ha.trans hb.symm))

/-- Exact number of finite-query reports; this is a natural-number count of
occurrence pairs, with no machine-time interpretation. -/
theorem candidatePairIds_length (L R : OccurrenceList α)
    (category : α → Fin n → Fin 3) :
    (candidatePairIds L R category).length =
      ∑ i : L.ID, ∑ j : R.ID,
        if Compatible category (L.value i) (R.value j) then 1 else 0 := by
  have he : (candidatePairIds L R category).toFinset =
      Finset.univ.filter (fun p : L.ID × R.ID =>
        Compatible category (L.value p.1) (R.value p.2)) := by
    ext p
    simp [mem_candidatePairIds]
  rw [← List.toFinset_card_of_nodup (candidatePairIds_nodup L R category), he,
    Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

/-- Full geometric checking and one independent coin for each reported pair.
The coin's key is the pair ID, not the query position or a vector value. -/
def retainedPairIds (L R : OccurrenceList α) (category : α → Fin n → Fin 3)
    (accept : α → α → Prop) (b : L.ID × R.ID → Bool) : List (L.ID × R.ID) :=
  (candidatePairIds L R category).filter fun p =>
    accept (L.value p.1) (R.value p.2) ∧ b p = true

theorem retainedPairIds_nodup (L R : OccurrenceList α)
    (category : α → Fin n → Fin 3) (accept : α → α → Prop)
    (b : L.ID × R.ID → Bool) :
    (retainedPairIds L R category accept b).Nodup :=
  (candidatePairIds_nodup L R category).filter _

/-- Coverage is the exact alignment obligation on the category construction:
every geometrically legal pair passes the category prefilter. -/
theorem mem_retainedPairIds (L R : OccurrenceList α)
    (category : α → Fin n → Fin 3) (accept : α → α → Prop)
    (cover : ∀ i j, accept (L.value i) (R.value j) →
      Compatible category (L.value i) (R.value j))
    (b : L.ID × R.ID → Bool) (p : L.ID × R.ID) :
    p ∈ retainedPairIds L R category accept b ↔
      accept (L.value p.1) (R.value p.2) ∧ b p = true := by
  simp only [retainedPairIds, List.mem_filter, mem_candidatePairIds, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨cover _ _ h.1, h⟩⟩

def retrievalOutput (L R : OccurrenceList α) (category : α → Fin n → Fin 3)
    (value : α → α → β) (accept : α → α → Prop)
    (b : L.ID × R.ID → Bool) : OccurrenceList β :=
  OccurrenceList.ofList ((retainedPairIds L R category accept b).map fun p =>
    value (L.value p.1) (R.value p.2))

/-- A general bridge from a unique-ID traversal to T12's finite-set reference
enumeration.  The equivalence preserves each ID, including equal payloads. -/
theorem ofList_map_renaming_listOfFinset {I : Type*} (ids : List I)
    (hids : ids.Nodup) (s : Finset I) (hs : ∀ i, i ∈ ids ↔ i ∈ s)
    (value : I → β) :
    OccurrenceList.Renaming (OccurrenceList.ofList (ids.map value))
      (Merge.listOfFinset s value) := by
  let e : Fin ids.length ≃ {i // i ∈ ids} := hids.getEquiv ids
  let m : {i // i ∈ ids} ≃ ↥s := Equiv.subtypeEquivRight hs
  let f : Fin (ids.map value).length ≃ Fin ids.length :=
    finCongr (List.length_map value)
  refine ⟨f.trans (e.trans (m.trans s.equivFin)), ?_⟩
  intro i
  change value ↑(s.equivFin.symm
    (s.equivFin (m (e (f i))))) = (ids.map value).get i
  simp only [Equiv.symm_apply_apply]
  change value (ids.get (f i)) = (ids.map value).get i
  have hi : i.val < ids.length := by
    have hh : i.val < (ids.map value).length := i.isLt
    rw [List.length_map] at hh
    exact hh
  change value (ids[i.val]'hi) = (ids.map value)[i.val]
  exact (List.getElem_map value).symm

/-- Pointwise coupling with T12, for the very same pair-ID coin function.
No fresh distribution, matching rule, or list-order assumption is introduced. -/
theorem retrievalOutput_renaming_output (L R : OccurrenceList α)
    (category : α → Fin n → Fin 3) (value : α → α → β)
    (accept : α → α → Prop)
    (cover : ∀ i j, accept (L.value i) (R.value j) →
      Compatible category (L.value i) (R.value j))
    (b : L.ID × R.ID → Bool) :
    OccurrenceList.Renaming (retrievalOutput L R category value accept b)
      (Merge.output L R value accept b) := by
  apply ofList_map_renaming_listOfFinset
    (retainedPairIds L R category accept b)
    (retainedPairIds_nodup L R category accept b)
    (Finset.univ.filter (fun p => accept (L.value p.1) (R.value p.2) ∧ b p = true))
    _ (fun p => value (L.value p.1) (R.value p.2))
  intro p
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    mem_retainedPairIds L R category accept cover b p

/-- Same T12 independent coins, observed through the finite-query traversal. -/
def retrievalLaw (q : ℝ≥0) (hq : q ≤ 1) (L R : OccurrenceList α)
    (category : α → Fin n → Fin 3) (value : α → α → β)
    (accept : α → α → Prop) : RandomList β :=
  (Merge.identityCoins (I := L.ID × R.ID) q hq).map
    (retrievalOutput L R category value accept)

/-- Equality of the entire pushforward PMF for every observation invariant
under occurrence-ID renaming.  This asserts a distributional coupling without
identifying the two list orders. -/
theorem retrievalLaw_observable_pmf_eq {γ : Type*} (q : ℝ≥0) (hq : q ≤ 1)
    (L R : OccurrenceList α) (category : α → Fin n → Fin 3)
    (value : α → α → β) (accept : α → α → Prop)
    (cover : ∀ i j, accept (L.value i) (R.value j) →
      Compatible category (L.value i) (R.value j))
    (observable : OccurrenceList β → γ)
    (hinvariant : ∀ U V, OccurrenceList.Renaming U V → observable U = observable V) :
    ((retrievalLaw q hq L R category value accept).pmf.map observable) =
      ((Merge.pairLaw q hq L R value accept).pmf.map observable) := by
  change (((Merge.identityCoins (I := L.ID × R.ID) q hq).pmf.map
    (retrievalOutput L R category value accept)).map observable) =
    (((Merge.identityCoins (I := L.ID × R.ID) q hq).pmf.map
      (Merge.output L R value accept)).map observable)
  rw [PMF.map_comp, PMF.map_comp]
  apply congrArg (fun f => (Merge.identityCoins (I := L.ID × R.ID) q hq).pmf.map f)
  funext b
  exact hinvariant _ _ (retrievalOutput_renaming_output L R category value accept cover b)

/-- Actual rational-grid classification, using the thresholds and endpoint
conventions proved in `Internal`. -/
def gridCategory {δ : ℚ} (R : ℚ) (x : Grid.grid n δ) : Fin n → Fin 3 :=
  fun i => Internal.category R (x.val i)

/-- Concrete geometry discharges the generic category coverage obligation. -/
theorem gridCategory_cover {δ R S : ℚ} (hR : 0 ≤ R) (hSR : S ≤ R)
    (L M : OccurrenceList (Grid.grid n δ)) :
    ∀ i j, Merge.gridAccept R S (L.value i) (M.value j) →
      Compatible (gridCategory R) (L.value i) (M.value j) := by
  intro i j h
  exact Internal.gridAccept_implies_candidate hR hSR h

def gridCandidateIds {δ : ℚ} (R : ℚ) (L M : OccurrenceList (Grid.grid n δ)) :
    List (L.ID × M.ID) := candidatePairIds L M (gridCategory R)

theorem gridCandidateIds_nodup {δ : ℚ} (R : ℚ)
    (L M : OccurrenceList (Grid.grid n δ)) :
    (gridCandidateIds R L M).Nodup := candidatePairIds_nodup L M (gridCategory R)

/-- A real cast of the exact occurrence-pair count, ready to be used inside a
finite expectation.  A report count has no machine-time interpretation. -/
theorem gridCandidateIds_length_real {δ : ℚ} (R : ℚ)
    (L M : OccurrenceList (Grid.grid n δ)) :
    ((gridCandidateIds R L M).length : ℝ) =
      ∑ p : L.ID × M.ID,
        if Internal.Candidate R (L.value p.1).val (M.value p.2).val then 1 else 0 := by
  rw [gridCandidateIds, candidatePairIds_length, Fintype.sum_prod_type]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rfl

def gridRetrievalOutput {δ : ℚ} (R S : ℚ) (L M : OccurrenceList (Grid.grid n δ))
    (b : L.ID × M.ID → Bool) : OccurrenceList (Grid.grid n δ) :=
  retrievalOutput L M (gridCategory R) (fun x y => x - y) (Merge.gridAccept R S) b

/-- The actual finite-query traversal with precisely T12's independent pair-ID
coin family.  Widths and child lists are fixed before the coins are sampled. -/
def gridRetrievalLaw {δ : ℚ} (R S : ℚ) (q : ℝ≥0) (hq : q ≤ 1)
    (L M : OccurrenceList (Grid.grid n δ)) : RandomList (Grid.grid n δ) :=
  retrievalLaw q hq L M (gridCategory R) (fun x y => x - y) (Merge.gridAccept R S)

theorem gridRetrievalLaw_observable_pmf_eq {γ : Type*} {δ R S : ℚ}
    (hR : 0 ≤ R) (hSR : S ≤ R) (q : ℝ≥0) (hq : q ≤ 1)
    (L M : OccurrenceList (Grid.grid n δ))
    (observable : OccurrenceList (Grid.grid n δ) → γ)
    (hinvariant : ∀ U V, OccurrenceList.Renaming U V → observable U = observable V) :
    (gridRetrievalLaw R S q hq L M).pmf.map observable =
      (Merge.pairLaw q hq L M (fun x y => x - y)
        (Merge.gridAccept R S)).pmf.map observable :=
  retrievalLaw_observable_pmf_eq q hq L M (gridCategory R) (fun x y => x - y)
    (Merge.gridAccept R S) (gridCategory_cover hR hSR L M) observable hinvariant

/-! The complete finite merge bridge keeps T12's shared root class and private
child product intact.  Only the observation is quotiented by the traversal's
ID-preserving reindexing; the T12 law itself is unchanged. -/
def gridSearchMergeLaw (B : RationalBasis n) (δ R S : ℚ)
    [Fintype (Grid.GridQuotient B δ)] (c : Grid.GridQuotient B δ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (q : ℝ≥0) (hq : q ≤ 1) : RandomList (Grid.grid n δ) :=
  (FiniteLaw.ofFintype (Grid.uniformPMF (Grid.GridQuotient B δ))).bind
    (fun a => ((children a).prod (children (a-c))).bind
      (fun LR => gridRetrievalLaw R S q hq LR.1 LR.2))

theorem gridSearchMergeLaw_observable_pmf_eq {γ : Type*}
    (B : RationalBasis n) {δ R S : ℚ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hSR : S ≤ R)
    [Fintype (Grid.GridQuotient B δ)] (c : Grid.GridQuotient B δ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (q : ℝ≥0) (hq : q ≤ 1)
    (observable : OccurrenceList (Grid.grid n δ) → γ)
    (hinvariant : ∀ U V, OccurrenceList.Renaming U V → observable U = observable V) :
    (gridSearchMergeLaw B δ R S c children q hq).pmf.map observable =
      (Merge.gridMergeLaw B δ R S c children q hq).pmf.map observable := by
  unfold gridSearchMergeLaw Merge.gridMergeLaw Merge.mergeLaw FiniteLaw.bind FiniteLaw.prod
  rw [PMF.map_bind, PMF.map_bind]
  apply congrArg (fun k =>
    (FiniteLaw.ofFintype (Grid.uniformPMF (Grid.GridQuotient B δ))).pmf.bind k)
  funext a
  rw [PMF.map_bind, PMF.map_bind]
  apply congrArg (fun k =>
    ((children a).prod (children (a-c))).pmf.bind k)
  funext LR
  exact gridRetrievalLaw_observable_pmf_eq hR hSR q hq LR.1 LR.2
    observable hinvariant

end LinftySVP.Search.InternalWork

/-! ## Runtime geometry and difference output

The arrays below store signed grid coordinates: the represented rational
coordinate is `δ * a`. The two radius headers represent `R = δ*r/t` and
`S = δ*s/t`, with positive `δ,t`. Thus all four half-open face tests use exact
integer cross products. No rational normalization, rounding, or boundary band
is involved. The code uses the same control-14 ABI as the prefix query.
-/

namespace LinftySVP.Search.InternalWork.Geometry

set_option Elab.async false
set_option linter.unusedSimpArgs false

open Algorithm Algorithm.Structured
open Moments

end LinftySVP.Search.InternalWork.Geometry

/-! ## Sequential retention calls in the actual candidate order

Unlike `retrievalLaw`, the loop below samples only the legal reported pairs.
Its full law is proved from mutual independence, not merely the first two
coin moments. No coin is shared by distinct pair IDs or consumed for a pair
which failed the deterministic geometry check.
-/

namespace LinftySVP.Search.InternalWork

open Moments
open scoped ENNReal

open Algorithm.LeafRandomLoop

end LinftySVP.Search.InternalWork

namespace LinftySVP.Search.Internal

open Moments

variable {α C : Type*}

/-- Precisely the support and first-moment data needed by candidate counting. -/
structure CountIntensity (p : RandomList α) (s : Finset α) (A : ℝ) : Prop where
  supported : ∀ L ∈ p.support, L.SupportedOn (s : Set α)
  mean_eq : ∀ x ∈ s, firstMoment p x = A

theorem CountIntensity.mean_eq_zero_outside {p : RandomList α} {s : Finset α}
    {A : ℝ} (h : CountIntensity p s A) {x : α} (hx : x ∉ s) :
    firstMoment p x = 0 := by
  rw [firstMoment]
  calc
    _ = p.expect (fun _ => (0 : ℝ)) := by
      apply p.expect_congr
      intro L hL
      rw [OccurrenceList.count_eq_zero_of_not_mem (h.supported L hL) hx]
      simp
    _ = 0 := p.expect_const 0

theorem countIntensity_of_momentBounds {p : RandomList α} {s : Finset α} {A K : ℝ}
    (h : MomentBounds p s A K) : CountIntensity p s A := ⟨h.supported, h.mean_eq⟩

def ConditionalCountIntensity (p : C → RandomList α) (label : α → C)
    (s : Finset α) (A : ℝ) : Prop :=
  ∀ c, CountIntensity (p c) (s.filter (fun x => label x = c)) A

/-- Private child randomness is multiplied only after both laws are fixed. -/
theorem expect_pair_sum (p r : RandomList α) (s t : Finset α)
    (hp : ∀ L ∈ p.support, L.SupportedOn (s : Set α))
    (hr : ∀ R ∈ r.support, R.SupportedOn (t : Set α)) (f : α → α → ℝ) :
    (p.prod r).expect (fun LR =>
      ∑ ij : LR.1.ID × LR.2.ID, f (LR.1.value ij.1) (LR.2.value ij.2)) =
      ∑ x ∈ s, ∑ y ∈ t, firstMoment p x * firstMoment r y * f x y := by
  rw [FiniteLaw.expect_prod]
  have he (L : OccurrenceList α) (hL : L ∈ p.support) :
      r.expect (fun R => ∑ ij : L.ID × R.ID,
        f (L.value ij.1) (R.value ij.2)) =
      r.expect (fun R => ∑ x ∈ s, ∑ y ∈ t,
        (L.count x : ℝ) * R.count y * f x y) := by
    apply r.expect_congr
    intro R hR
    exact Merge.weighted_pair_kernel L R s t (hp L hL) (hr R hR) f
  calc
    _ = p.expect (fun L => r.expect (fun R => ∑ x ∈ s, ∑ y ∈ t,
        (L.count x : ℝ) * R.count y * f x y)) := p.expect_congr he
    _ = _ := by
      simp_rw [Merge.expect_sum, mul_assoc, FiniteLaw.expect_const_mul,
        FiniteLaw.expect_mul_const]
      rfl

/-- Each pair of values occupies exactly one pair of quotient fibers. -/
theorem average_pair_fibers [Fintype C] (s t : Finset α) (label : α → C)
    (f : α → α → ℝ) :
    Grid.uniformAverage (C × C) (fun ab =>
      ∑ x ∈ s, ∑ y ∈ t,
        if label x = ab.1 ∧ label y = ab.2 then f x y else 0) =
      (∑ x ∈ s, ∑ y ∈ t, f x y) / (Fintype.card C : ℝ)^2 := by
  unfold Grid.uniformAverage
  simp only [Fintype.card_prod, Nat.cast_mul, pow_two]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Fintype.sum_prod_type]
  have hi (a b : C) :
      (if label x = a ∧ label y = b then f x y else 0) =
        if label x = a then (if label y = b then f x y else 0) else 0 := by
    split_ifs <;> simp_all
  simp_rw [hi]
  simp

theorem expect_pair_sum_fixed_classes
    (left right : C → RandomList α) (s : Finset α) (label : α → C)
    (A B : ℝ) (hleft : ConditionalCountIntensity left label s A)
    (hright : ConditionalCountIntensity right label s B) (a b : C)
    (f : α → α → ℝ) :
    ((left a).prod (right b)).expect (fun LR =>
      ∑ ij : LR.1.ID × LR.2.ID, f (LR.1.value ij.1) (LR.2.value ij.2)) =
      A * B * ∑ x ∈ s, ∑ y ∈ s,
        if label x = a ∧ label y = b then f x y else 0 := by
  rw [expect_pair_sum (left a) (right b) s s]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases ha : label x = a <;> by_cases hb : label y = b
    · rw [(hleft a).mean_eq x (by simp [hx, ha]),
        (hright b).mean_eq y (by simp [hy, hb])]
      simp [ha, hb]
    · rw [(hright b).mean_eq_zero_outside (by simp [hb])]
      simp [hb]
    · rw [(hleft a).mean_eq_zero_outside (by simp [ha])]
      simp [ha]
    · rw [(hleft a).mean_eq_zero_outside (by simp [ha])]
      simp [ha]
  · intro L hL i
    exact (Finset.mem_filter.mp ((hleft a).supported L hL i)).1
  · intro R hR i
    exact (Finset.mem_filter.mp ((hright b).supported R hR i)).1

/-- T05's shear transports the shared parent/child shift to two uniform classes. -/
theorem average_pair_sum [Fintype C] [AddCommGroup C]
    (left right : C → RandomList α) (s : Finset α) (label : α → C)
    (A B : ℝ) (hleft : ConditionalCountIntensity left label s A)
    (hright : ConditionalCountIntensity right label s B) (f : α → α → ℝ) :
    Grid.uniformAverage (C × C) (fun ca =>
      ((left ca.2).prod (right (ca.2-ca.1))).expect (fun LR =>
        ∑ ij : LR.1.ID × LR.2.ID, f (LR.1.value ij.1) (LR.2.value ij.2))) =
      A * B * (∑ x ∈ s, ∑ y ∈ s, f x y) / (Fintype.card C : ℝ)^2 := by
  simp_rw [expect_pair_sum_fixed_classes left right s label A B hleft hright]
  have hs := Grid.uniformAverage_pairShear (A := C) (fun ab =>
    A * B * ∑ x ∈ s, ∑ y ∈ s,
      if label x = ab.1 ∧ label y = ab.2 then f x y else 0)
  rw [hs]
  rw [Grid.uniformAverage, ← Finset.mul_sum]
  have ha := average_pair_fibers s s label f
  unfold Grid.uniformAverage at ha
  rw [mul_div_assoc, ha]
  ring

/-- Uniform parent class and child shift, followed by private child draws. -/
def privateChildrenLaw [Fintype C] [AddCommGroup C]
    (left right : C → RandomList α) : FiniteLaw (OccurrenceList α × OccurrenceList α) :=
  (FiniteLaw.ofFintype (Grid.uniformPMF (C × C))).bind
    (fun ca => (left ca.2).prod (right (ca.2-ca.1)))

theorem expect_privateChildren_pair_sum [Fintype C] [AddCommGroup C]
    (left right : C → RandomList α) (s : Finset α) (label : α → C)
    (A B : ℝ) (hleft : ConditionalCountIntensity left label s A)
    (hright : ConditionalCountIntensity right label s B) (f : α → α → ℝ) :
    (privateChildrenLaw left right).expect (fun LR =>
      ∑ ij : LR.1.ID × LR.2.ID, f (LR.1.value ij.1) (LR.2.value ij.2)) =
      A * B * (∑ x ∈ s, ∑ y ∈ s, f x y) / (Fintype.card C : ℝ)^2 := by
  rw [privateChildrenLaw, FiniteLaw.expect_bind,
    FiniteLaw.expect_uniform _ (Grid.uniformPMF_apply _)]
  exact average_pair_sum left right s label A B hleft hright f

theorem intensity_div_class_card {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (m : ℕ) (hm : 0 < m)
    (hR : R = m * δ) (N : ℝ) :
    Merge.intensity n N (covolume B) R / Fintype.card (Grid.GridQuotient B δ) =
      N / (2 * (m : ℝ))^n := by
  have hD := (covolume_pos hB).ne'
  rw [← Nat.card_eq_fintype_card, Grid.card_gridQuotient B hB δ hδ hgrid]
  simp only [Merge.intensity, hR, Rat.cast_mul, Rat.cast_natCast, mul_pow]
  field_simp

theorem sum_grid_candidates {n : ℕ} {δ R : ℚ} :
    (∑ x ∈ gridPoints (n := n) δ R,
      ∑ y ∈ gridPoints (n := n) δ R,
        if Candidate R x.val y.val then (1 : ℝ) else 0) =
      (gridCandidatePairs (n := n) δ R).card := by
  rw [gridCandidatePairs, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact (Finset.sum_product (gridPoints (n := n) δ R) (gridPoints (n := n) δ R)
    (fun p : Grid.grid n δ × Grid.grid n δ =>
      if Candidate R p.1.val p.2.val then (1 : ℝ) else 0)).symm

/-- Exact candidate expectation for the actual T12 child sets and intensity.
No second-moment inequality is used in this calculation. -/
theorem expect_grid_candidates {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (m : ℕ) (hm : 0 < m) (hm6 : 6 ∣ m)
    (hR : R = m * δ) (N : ℝ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (hchildren : ∀ a, CountIntensity (children a) (Merge.childSet B δ R a)
      (Merge.intensity n N (covolume B) R)) :
    (privateChildrenLaw children children).expect (fun LR =>
      ∑ ij : LR.1.ID × LR.2.ID,
        if Candidate R (LR.1.value ij.1).val (LR.2.value ij.2).val then (1 : ℝ) else 0) =
      N^2 * candidateFraction m ^ n := by
  classical
  have hi : ConditionalCountIntensity children (Grid.classOf B δ) (gridPoints δ R)
      (Merge.intensity n N (covolume B) R) := by
    intro a
    refine ⟨?_, ?_⟩
    · intro L hL i
      have hp := (Merge.mem_childSet B hδ a _).mp ((hchildren a).supported L hL i)
      simpa only [Finset.mem_coe, Finset.mem_filter, mem_gridPoints hδ] using hp
    · intro x hx
      simp only [Finset.mem_filter, mem_gridPoints hδ] at hx
      exact (hchildren a).mean_eq x ((Merge.mem_childSet B hδ a x).mpr hx)
  rw [expect_privateChildren_pair_sum children children (gridPoints δ R)
    (Grid.classOf B δ) _ _ hi hi
      (fun x y => if Candidate R x.val y.val then 1 else 0), sum_grid_candidates,
    card_gridCandidatePairs_real_of_six_dvd hδ hm6 hm hR]
  have he := intensity_div_class_card B hB hδ hgrid m hm hR N
  calc
    _ = (Merge.intensity n N (covolume B) R /
        Fintype.card (Grid.GridQuotient B δ))^2 *
        (((2 * (m : ℝ))^2 * candidateFraction m)^n) := by ring
    _ = _ := by
      have hpow : ((2 * (m : ℝ))^2)^n = ((2 * (m : ℝ))^n)^2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [he, div_pow, mul_pow ((2 * (m : ℝ))^2) _ n, hpow]
      field_simp

/-- Explicit constant one in the exponential grid correction. -/
theorem candidateFraction_pow_le_exp {m : ℝ} (hm : 0 < m) (n : ℕ)
    (hf : 0 ≤ candidateFraction m) :
    candidateFraction m ^ n ≤ (2/3 : ℝ)^n * Real.exp (n/m) := by
  have he := Real.add_one_le_exp (1/m)
  have hb : candidateFraction m ≤ (2/3 : ℝ) * Real.exp (1/m) := by
    have hn : 0 ≤ 1/(4*m^2) := by positivity
    have heq : 2/(3*m) = (2/3 : ℝ)*(1/m) := by ring
    unfold candidateFraction
    rw [heq]
    nlinarith
  calc
    _ ≤ ((2/3 : ℝ) * Real.exp (1/m))^n := pow_le_pow_left₀ hf hb _
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

/-- The counted random variable is the length of T14's actual candidate
traversal, including repeated payloads at different occurrence IDs. -/
theorem expect_gridCandidateIds_length {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (m : ℕ) (hm : 0 < m) (hm6 : 6 ∣ m)
    (hR : R = m * δ) (N : ℝ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (hchildren : ∀ a, CountIntensity (children a) (Merge.childSet B δ R a)
      (Merge.intensity n N (covolume B) R)) :
    (privateChildrenLaw children children).expect (fun LR =>
      ((InternalWork.gridCandidateIds R LR.1 LR.2).length : ℝ)) =
      N^2 * candidateFraction m ^ n := by
  simp_rw [InternalWork.gridCandidateIds_length_real]
  exact expect_grid_candidates B hB hδ hgrid m hm hm6 hR N children hchildren

theorem expect_gridCandidateIds_length_le {n : ℕ} (B : RationalBasis n)
    (hB : B.det ≠ 0) {δ R : ℚ} (hδ : 0 < δ)
    (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (m : ℕ) (hm : 0 < m) (hm6 : 6 ∣ m)
    (hR : R = m * δ) (N : ℝ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (hchildren : ∀ a, CountIntensity (children a) (Merge.childSet B δ R a)
      (Merge.intensity n N (covolume B) R)) :
    (privateChildrenLaw children children).expect (fun LR =>
      ((InternalWork.gridCandidateIds R LR.1 LR.2).length : ℝ)) ≤
      N^2 * (2/3 : ℝ)^n * Real.exp ((n : ℝ)/m) := by
  rw [expect_gridCandidateIds_length B hB hδ hgrid m hm hm6 hR N children hchildren]
  have hf : 0 ≤ candidateFraction (m : ℝ) := by
    rw [← candidatePairs1_fraction_of_six_dvd hδ hm6 hm hR]
    positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact (mul_le_mul_of_nonneg_left (candidateFraction_pow_le_exp hm' n hf)
    (sq_nonneg N)).trans_eq (by ring)

/-- Support and first moments already determine the expected list length. -/
theorem CountIntensity.expect_length {p : RandomList α} {s : Finset α} {A : ℝ}
    (h : CountIntensity p s A) : p.expect (fun L => (L.length : ℝ)) = A * s.card := by
  calc
    _ = p.expect (fun L => ∑ x ∈ s, (L.count x : ℝ)) := by
      apply p.expect_congr
      intro L hL
      exact_mod_cast (OccurrenceList.sum_count_of_supported L s (h.supported L hL)).symm
    _ = ∑ x ∈ s, firstMoment p x := Merge.expect_sum p s _
    _ = A * s.card := by
      rw [Finset.sum_congr rfl (fun x hx => h.mean_eq x hx)]
      simp [mul_comm]

theorem average_child_length [Fintype C]
    (children : C → RandomList α) (s : Finset α) (label : α → C) (A : ℝ)
    (hc : ConditionalCountIntensity children label s A) :
    Grid.uniformAverage C (fun c => (children c).expect (fun L => (L.length : ℝ))) =
      A * s.card / Fintype.card C := by
  unfold Grid.uniformAverage
  simp_rw [(hc _).expect_length]
  rw [← Finset.mul_sum]
  congr 2
  exact Geometry.sum_fiberCount s label

theorem privateChildren_length_left [Fintype C] [AddCommGroup C]
    (left right : C → RandomList α) :
    (privateChildrenLaw left right).expect (fun LR => (LR.1.length : ℝ)) =
      Grid.uniformAverage C (fun c => (left c).expect (fun L => (L.length : ℝ))) := by
  rw [privateChildrenLaw, FiniteLaw.expect_bind,
    FiniteLaw.expect_uniform _ (Grid.uniformPMF_apply _)]
  simp_rw [FiniteLaw.expect_prod, FiniteLaw.expect_const]
  simp only [Grid.uniformAverage, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem privateChildren_length_right [Fintype C] [AddCommGroup C]
    (left right : C → RandomList α) :
    (privateChildrenLaw left right).expect (fun LR => (LR.2.length : ℝ)) =
      Grid.uniformAverage C (fun c => (right c).expect (fun L => (L.length : ℝ))) := by
  rw [privateChildrenLaw, FiniteLaw.expect_bind,
    FiniteLaw.expect_uniform _ (Grid.uniformPMF_apply _)]
  simp_rw [FiniteLaw.expect_prod, FiniteLaw.expect_const]
  have he := Grid.uniformAverage_pairShear (A := C)
    (fun ab => (right ab.2).expect (fun L => (L.length : ℝ)))
  change Grid.uniformAverage (C × C) (fun ca =>
    (right (ca.2-ca.1)).expect (fun L => (L.length : ℝ))) = _
  rw [he]
  simp only [Grid.uniformAverage, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem conditionalCountIntensity_grid {n : ℕ} (B : RationalBasis n)
    {δ R : ℚ} (hδ : 0 < δ) (A : ℝ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (hchildren : ∀ a, CountIntensity (children a) (Merge.childSet B δ R a) A) :
    ConditionalCountIntensity children (Grid.classOf B δ) (gridPoints δ R) A := by
  intro a
  refine ⟨?_, ?_⟩
  · intro L hL i
    have hp := (Merge.mem_childSet B hδ a _).mp ((hchildren a).supported L hL i)
    simpa only [Finset.mem_coe, Finset.mem_filter, mem_gridPoints hδ] using hp
  · intro x hx
    simp only [Finset.mem_filter, mem_gridPoints hδ] at hx
    exact (hchildren a).mean_eq x ((Merge.mem_childSet B hδ a x).mpr hx)

theorem grid_average_child_length {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (m : ℕ) (hm : 0 < m)
    (hR : R = m * δ) (N : ℝ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (hchildren : ∀ a, CountIntensity (children a) (Merge.childSet B δ R a)
      (Merge.intensity n N (covolume B) R)) :
    Grid.uniformAverage (Grid.GridQuotient B δ)
      (fun c => (children c).expect (fun L => (L.length : ℝ))) = N := by
  rw [average_child_length children (gridPoints δ R) (Grid.classOf B δ) _
    (conditionalCountIntensity_grid B hδ _ children hchildren)]
  have he : 2*R = (2*m : ℕ)*δ := by rw [hR]; push_cast; ring
  rw [gridPoints, he, Geometry.card_gridBoxPoints hδ]
  have hi := intensity_div_class_card B hB hδ hgrid m hm hR N
  calc
    _ = (Merge.intensity n N (covolume B) R /
      Fintype.card (Grid.GridQuotient B δ)) * (2*(m : ℝ))^n := by push_cast; ring
    _ = N := by rw [hi]; field_simp

theorem expect_grid_children_lengths {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (m : ℕ) (hm : 0 < m)
    (hR : R = m * δ) (N : ℝ)
    (children : Grid.GridQuotient B δ → RandomList (Grid.grid n δ))
    (hchildren : ∀ a, CountIntensity (children a) (Merge.childSet B δ R a)
      (Merge.intensity n N (covolume B) R)) :
    (privateChildrenLaw children children).expect (fun LR => (LR.1.length : ℝ)) = N ∧
    (privateChildrenLaw children children).expect (fun LR => (LR.2.length : ℝ)) = N := by
  rw [privateChildren_length_left, privateChildren_length_right]
  exact ⟨grid_average_child_length B hB hδ hgrid m hm hR N children hchildren,
    grid_average_child_length B hB hδ hgrid m hm hR N children hchildren⟩

end LinftySVP.Search.Internal

namespace LinftySVP.Search.InternalWork

open Moments

variable {α : Type*} {n : ℕ}

end LinftySVP.Search.InternalWork
