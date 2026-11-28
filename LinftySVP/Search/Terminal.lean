import LinftySVP.Search.PrefixTable
import LinftySVP.Search.TerminalReports
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt

/-!
# Terminal search on occurrence identities

Sorting and run formation below are executable finite algorithms.  Each run
is processed by a direct cross product or by one reusable two-class prefix
table.  The mathematical report count includes repeated values and zero
differences.  RAM refinement and charged resource bounds are separate from
these finite correctness statements.
-/

open scoped BigOperators

namespace LinftySVP.Search.Terminal

open Moments

variable {ι α : Type*} {n : ℕ}

/-- Integer ceiling square root. Only integer arithmetic and one comparison
are used; there is no floating-point rounding assumption. -/
def ceilSqrt (q : ℕ) : ℕ :=
  let a := Nat.sqrt q
  if a * a = q then a else a + 1

theorem ceilSqrt_sq (q : ℕ) : q ≤ ceilSqrt q * ceilSqrt q := by
  dsimp only [ceilSqrt]
  split_ifs with h
  · omega
  · exact (Nat.lt_succ_sqrt q).le

theorem ceilSqrt_minimal (q k : ℕ) (h : q ≤ k * k) : ceilSqrt q ≤ k := by
  dsimp only [ceilSqrt]
  split_ifs with he
  · nlinarith
  · have hs := Nat.sqrt_le q
    have hlt : Nat.sqrt q < k := by
      by_contra hn
      have hk : k ≤ Nat.sqrt q := by omega
      have hmul := Nat.mul_self_le_mul_self hk
      have : Nat.sqrt q * Nat.sqrt q = q := by omega
      exact he this
    omega

theorem ceilSqrt_le_twice_sqrt {q : ℕ} (h : 0 < q) :
    ceilSqrt q ≤ 2 * Nat.sqrt q := by
  have hp := (Nat.sqrt_pos.mpr h)
  dsimp only [ceilSqrt]
  split_ifs <;> omega

/-- The threshold used by the terminal small/large group split. -/
def threshold (n : ℕ) : ℕ := ceilSqrt (2 ^ n)

theorem threshold_square (n : ℕ) : 2 ^ n ≤ threshold n * threshold n :=
  ceilSqrt_sq _

theorem threshold_real_bounds (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ n) ≤ (threshold n : ℝ) ∧
      (threshold n : ℝ) ≤ 2 * Real.sqrt ((2 : ℝ) ^ n) := by
  constructor
  · apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg _, ?_⟩
    simpa only [pow_two] using (show ((2 : ℝ) ^ n) ≤
      (threshold n : ℝ) * (threshold n : ℝ) by exact_mod_cast threshold_square n)
  · have hnat := ceilSqrt_le_twice_sqrt (Nat.two_pow_pos n)
    have hr : (Nat.sqrt (2 ^ n) : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ n) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast Nat.sqrt_le' (2 ^ n)
    have hc : (threshold n : ℝ) ≤ 2 * (Nat.sqrt (2 ^ n) : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- The small cross product is bounded even if one side is empty. -/
theorem smallGroup_pairs (H l r : ℕ) (h : l + r ≤ H) : l * r ≤ H * (l + r) := by
  nlinarith

/-- Charge one table of `q` cells to each heavy group. -/
theorem heavy_table_charge (q H size : ℕ) (hq : q ≤ H * H) (hs : H < size) :
    q ≤ H * size := by
  exact hq.trans (Nat.mul_le_mul_left H hs.le)

/-- A run retains its label and every original occurrence identity. -/
structure Group (ι : Type*) where
  label : ℕ
  members : List ι
  deriving DecidableEq

/-- Prepend to the first equal-label run, or start a new run.  Only the first
run is inspected: on sorted input this is a linear grouping pass. -/
def runs (key : ι → ℕ) : List ι → List (Group ι)
  | [] => []
  | x :: xs =>
    match runs key xs with
    | [] => [⟨key x, [x]⟩]
    | g :: gs =>
      if key x = g.label then { g with members := x :: g.members } :: gs
      else ⟨key x, [x]⟩ :: g :: gs

theorem runs_flatMap (key : ι → ℕ) (xs : List ι) :
    (runs key xs).flatMap Group.members = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [runs]
    cases h : runs key xs with
    | nil => simpa [h] using congrArg (List.cons x) ih
    | cons g gs =>
      dsimp only
      split_ifs <;> simp [(by simpa [h] using ih)]

theorem runs_nonempty (key : ι → ℕ) (xs : List ι) :
    ∀ g ∈ runs key xs, g.members ≠ [] := by
  induction xs with
  | nil => simp [runs]
  | cons x xs ih =>
    simp only [runs]
    cases h : runs key xs with
    | nil => simp
    | cons g gs =>
      dsimp only
      split_ifs <;> simp_all

theorem runs_homogeneous (key : ι → ℕ) (xs : List ι) :
    ∀ g ∈ runs key xs, ∀ x ∈ g.members, key x = g.label := by
  induction xs with
  | nil => simp [runs]
  | cons x xs ih =>
    simp only [runs]
    cases h : runs key xs with
    | nil => simp
    | cons g gs =>
      have hi : (∀ y ∈ g.members, key y = g.label) ∧
          ∀ a ∈ gs, ∀ y ∈ a.members, key y = a.label := by simpa [h] using ih
      dsimp only
      split_ifs <;> simp_all
      all_goals exact hi.2

theorem runs_member (key : ι → ℕ) {xs : List ι} {g : Group ι}
    (hg : g ∈ runs key xs) {x : ι} (hx : x ∈ g.members) : x ∈ xs := by
  rw [← runs_flatMap key xs]
  exact List.mem_flatMap.mpr ⟨g, hg, hx⟩

theorem runs_labels_strict (key : ι → ℕ) {xs : List ι}
    (hs : xs.Pairwise (fun x y => key x ≤ key y)) :
    (runs key xs).Pairwise (fun g h => g.label < h.label) := by
  induction xs with
  | nil => simp [runs]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    have hi := ih hxs
    have hmin : ∀ g ∈ runs key xs, key x ≤ g.label := by
      intro g hg
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (runs_nonempty key xs g hg)
      rw [← runs_homogeneous key xs g hg y hy]
      exact hx y (runs_member key hg hy)
    simp only [runs]
    cases h : runs key xs with
    | nil => simp
    | cons g gs =>
      have hi' : (g :: gs).Pairwise (fun a b => a.label < b.label) := by simpa [h] using hi
      by_cases he : key x = g.label
      · simpa [he] using hi'
      · simp only [he, ↓reduceIte]
        apply List.pairwise_cons.mpr
        refine ⟨?_, hi'⟩
        have hg : key x < g.label := lt_of_le_of_ne (hmin g (by simp [h])) he
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hg
        · exact hg.trans ((List.pairwise_cons.mp hi').1 a ha)

/-- Mergesort compares only labels of actual records; it never enumerates the
label universe.  The following run pass groups adjacent equal labels. -/
def groups (key : ι → ℕ) (xs : List ι) : List (Group ι) :=
  runs key (xs.mergeSort fun x y => key x ≤ key y)

theorem groups_flatMap_perm (key : ι → ℕ) (xs : List ι) :
    ((groups key xs).flatMap Group.members).Perm xs := by
  rw [groups, runs_flatMap]
  exact List.mergeSort_perm _ _

theorem groups_labels_strict (key : ι → ℕ) (xs : List ι) :
    (groups key xs).Pairwise (fun g h => g.label < h.label) := by
  apply runs_labels_strict
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun x y => decide (key x ≤ key y))
    (fun a b c hab hbc => by simp_all only [decide_eq_true_eq]; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) xs

theorem groups_homogeneous (key : ι → ℕ) (xs : List ι) :
    ∀ g ∈ groups key xs, ∀ x ∈ g.members, key x = g.label :=
  runs_homogeneous _ _

theorem groups_labels_nodup (key : ι → ℕ) (xs : List ι) :
    ((groups key xs).map Group.label).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact (groups_labels_strict key xs).imp (fun h => Nat.ne_of_lt h)

theorem groups_mem_iff (key : ι → ℕ) (xs : List ι) (x : ι) :
    (∃ g ∈ groups key xs, x ∈ g.members) ↔ x ∈ xs := by
  rw [← List.mem_flatMap, (groups_flatMap_perm key xs).mem_iff]

theorem groups_same_label (key : ι → ℕ) (xs : List ι)
    {g h : Group ι} (hg : g ∈ groups key xs) (hh : h ∈ groups key xs)
    (he : g.label = h.label) : g = h :=
  List.inj_on_of_nodup_map (groups_labels_nodup key xs) hg hh he

theorem groups_complete (key : ι → ℕ) (xs : List ι)
    {x y : ι} (hx : x ∈ xs) (hy : y ∈ xs) (he : key x = key y) :
    ∃ g ∈ groups key xs, x ∈ g.members ∧ y ∈ g.members := by
  obtain ⟨g, hg, hxg⟩ := (groups_mem_iff key xs x).mpr hx
  obtain ⟨h, hh, hyh⟩ := (groups_mem_iff key xs y).mpr hy
  have hgh : g = h := groups_same_label key xs hg hh
    ((groups_homogeneous key xs g hg x hxg).symm.trans
      (he.trans (groups_homogeneous key xs h hh y hyh)))
  exact ⟨g, hg, hxg, hgh ▸ hyh⟩

/-- The two sides have disjoint identity types, regardless of their values. -/
abbrev TaggedID (L R : OccurrenceList α) := L.ID ⊕ R.ID

def taggedIds (L R : OccurrenceList α) : List (TaggedID L R) :=
  (List.finRange L.length).map Sum.inl ++ (List.finRange R.length).map Sum.inr

def taggedValue (L R : OccurrenceList α) : TaggedID L R → α
  | .inl i => L.value i
  | .inr j => R.value j

@[simp] theorem mem_taggedIds (L R : OccurrenceList α) (i : TaggedID L R) :
    i ∈ taggedIds L R := by
  cases i <;> simp [taggedIds]

theorem taggedIds_nodup (L R : OccurrenceList α) : (taggedIds L R).Nodup := by
  simp only [taggedIds, List.nodup_append]
  refine ⟨(List.nodup_finRange _).map Sum.inl_injective,
    (List.nodup_finRange _).map Sum.inr_injective, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at ha hb
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨j, _, rfl⟩ := hb
  exact Sum.inl_ne_inr

def labelGroups (L R : OccurrenceList α) (label : α → ℕ) :
    List (Group (TaggedID L R)) := groups (label ∘ taggedValue L R) (taggedIds L R)

def leftIds (g : Group (ι ⊕ α)) : List ι := g.members.filterMap Sum.getLeft?
def rightIds (g : Group (ι ⊕ α)) : List α := g.members.filterMap Sum.getRight?

@[simp] theorem mem_leftIds (g : Group (ι ⊕ α)) (i : ι) :
    i ∈ leftIds g ↔ Sum.inl i ∈ g.members := by
  simp only [leftIds, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a <;> simp_all
  · intro h; exact ⟨.inl i, h, rfl⟩

@[simp] theorem mem_rightIds (g : Group (ι ⊕ α)) (i : α) :
    i ∈ rightIds g ↔ Sum.inr i ∈ g.members := by
  simp only [rightIds, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a <;> simp_all
  · intro h; exact ⟨.inr i, h, rfl⟩

/-- Category 0 means inside the half-open inner interval. -/
def category (inside : α → Fin n → Bool) (x : α) (k : Fin n) : Fin 2 :=
  if inside x k then 0 else 1

def complement (a : Fin 2) : Fin 2 := ⟨1 - a.val, by omega⟩

@[simp] theorem le_complement_category (inside : α → Fin n → Bool) (x y : α) (k : Fin n) :
    category inside y k ≤ complement (category inside x k) ↔
      inside x k = true ∨ inside y k = true := by
  by_cases hx : inside x k = true <;> by_cases hy : inside y k = true <;>
    simp [category, complement, hx, hy]

def Compatible (inside : α → Fin n → Bool) (x y : α) : Prop :=
  ∀ k, inside x k = true ∨ inside y k = true

instance (inside : α → Fin n → Bool) (x y : α) : Decidable (Compatible inside x y) :=
  inferInstanceAs (Decidable (∀ k, inside x k = true ∨ inside y k = true))

def queryBounds (inside : α → Fin n → Bool) (x : α) : ClassVector 2 n :=
  ClassVector.ofFn fun k => complement (category inside x k)

def rightRecords (R : OccurrenceList α) (inside : α → Fin n → Bool) (js : List R.ID) :
    List (PrefixRecord R.ID 2 n) :=
  js.map fun j => ⟨j, ClassVector.ofFn (category inside (R.value j))⟩

def smallReports (L R : OccurrenceList α) (inside : α → Fin n → Bool)
    (g : Group (TaggedID L R)) : List (L.ID × R.ID) :=
  (leftIds g).flatMap fun i =>
    ((rightIds g).filter fun j => Compatible inside (L.value i) (R.value j)).map fun j => (i, j)

/-- One table per large group, shared by all queries of that group. -/
def largeReports (L R : OccurrenceList α) (inside : α → Fin n → Bool)
    (g : Group (TaggedID L R)) : List (L.ID × R.ID) :=
  let table := buildPackedRecordQueryTree (rightRecords R inside (rightIds g))
  (leftIds g).flatMap fun i =>
    (table.query (queryBounds inside (L.value i))).map fun j => (i, j)

def groupReports (L R : OccurrenceList α) (inside : α → Fin n → Bool)
    (H : ℕ) (g : Group (TaggedID L R)) : List (L.ID × R.ID) :=
  if g.members.length ≤ H then smallReports L R inside g else largeReports L R inside g

def reports (L R : OccurrenceList α) (label : α → ℕ)
    (inside : α → Fin n → Bool) (H : ℕ) : List (L.ID × R.ID) :=
  (labelGroups L R label).flatMap (groupReports L R inside H)

theorem labelGroups_members_nodup (L R : OccurrenceList α) (label : α → ℕ)
    {g : Group (TaggedID L R)} (hg : g ∈ labelGroups L R label) : g.members.Nodup := by
  have hf : ((labelGroups L R label).flatMap Group.members).Nodup :=
    (groups_flatMap_perm _ _).nodup_iff.mpr (taggedIds_nodup L R)
  exact (List.nodup_flatMap.mp hf).1 g hg

theorem leftIds_nodup (g : Group (ι ⊕ α)) (h : g.members.Nodup) : (leftIds g).Nodup := by
  apply List.Nodup.filterMap (f := Sum.getLeft?) _ h
  intro a b c ha hb
  cases a <;> cases b <;> simp_all

theorem rightIds_nodup (g : Group (ι ⊕ α)) (h : g.members.Nodup) : (rightIds g).Nodup := by
  apply List.Nodup.filterMap (f := Sum.getRight?) _ h
  intro a b c ha hb
  cases a <;> cases b <;> simp_all

theorem rightRecords_unique (R : OccurrenceList α) (inside : α → Fin n → Bool)
    (js : List R.ID) (hj : js.Nodup) :
    ((rightRecords R inside js).map PrefixRecord.id).Nodup := by
  simpa [rightRecords, List.map_map, Function.comp_def] using hj

theorem mem_largeQuery (R : OccurrenceList α) (inside : α → Fin n → Bool)
    (js : List R.ID) (x : α) (j : R.ID) :
    j ∈ (buildPackedRecordQueryTree (rightRecords R inside js)).query
      (queryBounds inside x) ↔ j ∈ js ∧ Compatible inside x (R.value j) := by
  rw [packedQuery_eq_query, query_mem_iff]
  constructor
  · rintro ⟨r, hr, he, hd⟩
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hr
    dsimp only at he
    subst j'
    rw [ClassVector.dominated_iff_forall] at hd
    exact ⟨hj', fun k => (le_complement_category inside _ _ k).mp (by
      simpa [queryBounds] using hd k)⟩
  · rintro ⟨hj, hd⟩
    refine ⟨⟨j, ClassVector.ofFn (category inside (R.value j))⟩,
      List.mem_map.mpr ⟨j, hj, rfl⟩, rfl, ?_⟩
    rw [ClassVector.dominated_iff_forall]
    intro k
    simpa [queryBounds] using (le_complement_category inside _ _ k).mpr (hd k)

theorem mem_smallReports (L R : OccurrenceList α) (inside : α → Fin n → Bool)
    (g : Group (TaggedID L R)) (p : L.ID × R.ID) :
    p ∈ smallReports L R inside g ↔
      Sum.inl p.1 ∈ g.members ∧ Sum.inr p.2 ∈ g.members ∧
        Compatible inside (L.value p.1) (R.value p.2) := by
  simp [smallReports, List.mem_flatMap, Prod.ext_iff, and_assoc]

theorem mem_largeReports (L R : OccurrenceList α) (inside : α → Fin n → Bool)
    (g : Group (TaggedID L R)) (p : L.ID × R.ID) :
    p ∈ largeReports L R inside g ↔
      Sum.inl p.1 ∈ g.members ∧ Sum.inr p.2 ∈ g.members ∧
        Compatible inside (L.value p.1) (R.value p.2) := by
  simp [largeReports, List.mem_flatMap, mem_largeQuery, Prod.ext_iff, and_assoc]

theorem mem_groupReports (L R : OccurrenceList α) (inside : α → Fin n → Bool)
    (H : ℕ) (g : Group (TaggedID L R)) (p : L.ID × R.ID) :
    p ∈ groupReports L R inside H g ↔
      Sum.inl p.1 ∈ g.members ∧ Sum.inr p.2 ∈ g.members ∧
        Compatible inside (L.value p.1) (R.value p.2) := by
  unfold groupReports
  split_ifs
  · exact mem_smallReports _ _ _ _ _
  · exact mem_largeReports _ _ _ _ _

theorem groupReports_nodup (L R : OccurrenceList α) (inside : α → Fin n → Bool)
    (H : ℕ) (g : Group (TaggedID L R)) (hg : g.members.Nodup) :
    (groupReports L R inside H g).Nodup := by
  have hl := leftIds_nodup g hg
  have hr := rightIds_nodup g hg
  have aux (query : L.ID → List R.ID) (hq : ∀ i, (query i).Nodup) :
      ((leftIds g).flatMap fun i => (query i).map fun j => (i, j)).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (hq i).map (fun a b h => (Prod.mk.inj h).2)
    · apply hl.pairwise_of_forall_ne
      intro i _ j _ hij
      apply List.disjoint_left.mpr
      intro p hp hq
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hp
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hq
      exact hij (congrArg Prod.fst (ha.trans hb.symm))
  unfold groupReports
  split_ifs
  · exact aux _ (fun _ => hr.filter _)
  · exact aux _ (fun i =>
      (packedQuery_correct _ _ (rightRecords_unique R inside (rightIds g) hr)).1)

/-- Soundness and completeness for the concrete sorted/grouped traversal. -/
theorem mem_reports (L R : OccurrenceList α) (label : α → ℕ)
    (inside : α → Fin n → Bool) (H : ℕ) (p : L.ID × R.ID) :
    p ∈ reports L R label inside H ↔
      label (L.value p.1) = label (R.value p.2) ∧
        Compatible inside (L.value p.1) (R.value p.2) := by
  simp only [reports, List.mem_flatMap, mem_groupReports]
  constructor
  · rintro ⟨g, hg, hl, hr, hc⟩
    exact ⟨(groups_homogeneous _ _ g hg _ hl).trans
      (groups_homogeneous _ _ g hg _ hr).symm, hc⟩
  · rintro ⟨he, hc⟩
    obtain ⟨g, hg, hl, hr⟩ := groups_complete
      (label ∘ taggedValue L R) (taggedIds L R)
      (mem_taggedIds L R (.inl p.1)) (mem_taggedIds L R (.inr p.2)) he
    exact ⟨g, hg, hl, hr, hc⟩

/-- Every ordered pair is reported at most once.  Equal values at different
positions remain different ordered pairs. -/
theorem reports_nodup (L R : OccurrenceList α) (label : α → ℕ)
    (inside : α → Fin n → Bool) (H : ℕ) : (reports L R label inside H).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro g hg
    exact groupReports_nodup L R inside H g (labelGroups_members_nodup L R label hg)
  · have hf : ((labelGroups L R label).flatMap Group.members).Nodup :=
      (groups_flatMap_perm _ _).nodup_iff.mpr (taggedIds_nodup L R)
    have hd := (List.nodup_flatMap.mp hf).2
    apply hd.imp
    intro g h hgh
    apply List.disjoint_left.mpr
    intro p hp hq
    exact (List.disjoint_left.mp hgh)
      ((mem_groupReports _ _ _ _ _ _).mp hp).1
      ((mem_groupReports _ _ _ _ _ _).mp hq).1

/-- T18's materialized output count is exactly T17's occurrence report count. -/
theorem reports_length_eq_reportCount (L R : OccurrenceList α) (label : α → ℕ)
    (inside : α → Fin n → Bool) (H : ℕ) :
    (reports L R label inside H).length =
      reportCount (fun x y => label x = label y ∧ Compatible inside x y) L R := by
  classical
  have he : (reports L R label inside H).toFinset =
      Finset.univ.filter (fun p : L.ID × R.ID =>
        label (L.value p.1) = label (R.value p.2) ∧
          Compatible inside (L.value p.1) (R.value p.2)) := by
    ext p
    simp [mem_reports]
  rw [← List.toFinset_card_of_nodup (reports_nodup L R label inside H), he,
    Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [reportCount]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hp : label (L.value i) = label (R.value j) ∧
      Compatible inside (L.value i) (R.value j) <;> simp [hp]

theorem leftIds_length_add_rightIds (g : Group (ι ⊕ α)) :
    (leftIds g).length + (rightIds g).length = g.members.length := by
  rcases g with ⟨l, xs⟩
  dsimp only [leftIds, rightIds]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.filterMap_cons, Sum.getLeft?, Sum.getRight?, List.length_cons]
    all_goals omega

theorem labelGroups_total_size (L R : OccurrenceList α) (label : α → ℕ) :
    ((labelGroups L R label).map (fun g => g.members.length)).sum = L.length + R.length := by
  have h := (groups_flatMap_perm (label ∘ taggedValue L R) (taggedIds L R)).length_eq
  simpa [List.length_flatMap, labelGroups, taggedIds] using h

/-- Exact half-open inner-coordinate test on the given grid. -/
def gridInside (ell : ℚ) {δ : ℚ} (x : Grid.grid n δ) (k : Fin n) : Bool :=
  decide (-(ell / 2) ≤ x.val k ∧ x.val k < ell / 2)

theorem gridInside_correct {δ : ℚ} (hδ : 0 < δ) (ell : ℚ)
    (x : Grid.grid n δ) (k : Fin n) :
    gridInside ell x k = true ↔ x.val k ∈ Geometry.TerminalCorrelation.innerPoints δ ell := by
  have hg : x.val k ∈ Grid.translatedGrid1 δ 0 := by
    obtain ⟨z, hz⟩ := x.property k
    exact ⟨z, by simpa [Grid.point] using hz⟩
  simp only [gridInside, decide_eq_true_eq, Geometry.TerminalCorrelation.innerPoints,
    Grid.mem_intervalPoints hδ, hg, true_and, Set.mem_Ico]

theorem grid_compatible_iff {δ : ℚ} (hδ : 0 < δ) (R ell : ℚ)
    (x y : Grid.grid n δ)
    (hx : ∀ k, x.val k ∈ Geometry.TerminalCorrelation.outerPoints δ R)
    (hy : ∀ k, y.val k ∈ Geometry.TerminalCorrelation.outerPoints δ R) :
    Compatible (gridInside ell) x y ↔
      Geometry.TerminalCorrelation.CompatibleND δ R ell x.val y.val := by
  simp only [Compatible, Geometry.TerminalCorrelation.CompatibleND,
    Geometry.TerminalCorrelation.Compatible, hx, hy, true_and, gridInside_correct hδ]

end LinftySVP.Search.Terminal
