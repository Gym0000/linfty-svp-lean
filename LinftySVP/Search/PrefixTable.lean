import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic
import LinftySVP.Algorithm.Model
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.StructuredEffects

/-!
# Finite prefix tables

The tables in this file are finite vectors, not functions which perform a search
when evaluated.  Categories and record identifiers are deliberately separate:
different identifiers at the same category remain different reports.

The executable query reads cached counts and visits only positive branches.
The list of identifiers is stored only at leaves.  This is the high-level finite
algorithm; a refinement to the charged RAM of `Algorithm.Model` is a separate
obligation, not asserted by this file.
-/

namespace LinftySVP.Search

/-- A category vector, with its dimension checked by its type. -/
inductive ClassVector (s : ℕ) : ℕ → Type
  | nil : ClassVector s 0
  | cons {n : ℕ} : Fin s → ClassVector s n → ClassVector s (n + 1)
  deriving DecidableEq, Repr

namespace ClassVector

def Dominated {s : ℕ} : {n : ℕ} → ClassVector s n → ClassVector s n → Prop
  | 0, .nil, .nil => True
  | _ + 1, .cons a b, .cons u v => a ≤ u ∧ Dominated b v

/-- Bridge to the coordinate-function representation used by search clients. -/
def ofFn {s : ℕ} : {n : ℕ} → (Fin n → Fin s) → ClassVector s n
  | 0, _ => .nil
  | _ + 1, f => .cons (f 0) (ofFn (Fin.tail f))

def toFn {s : ℕ} : {n : ℕ} → ClassVector s n → Fin n → Fin s
  | 0, .nil => Fin.elim0
  | _ + 1, .cons a b => Fin.cons a (toFn b)

@[simp] theorem toFn_ofFn {s n : ℕ} (f : Fin n → Fin s) : toFn (ofFn f) = f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    change Fin.cons (f 0) (toFn (ofFn (Fin.tail f))) = f
    rw [ih]
    exact Fin.cons_self_tail f

@[simp] theorem ofFn_toFn {s n : ℕ} (b : ClassVector s n) : ofFn (toFn b) = b := by
  induction b with
  | nil => rfl
  | cons a b ih => simpa [ofFn, toFn] using congrArg (ClassVector.cons a) ih

def equivFunction (s n : ℕ) : ClassVector s n ≃ (Fin n → Fin s) where
  toFun := toFn
  invFun := ofFn
  left_inv := ofFn_toFn
  right_inv := toFn_ofFn

theorem dominated_iff_forall {s n : ℕ} (b u : ClassVector s n) :
    Dominated b u ↔ ∀ i, toFn b i ≤ toFn u i := by
  induction b with
  | nil => cases u; simp [Dominated]
  | cons a b ih =>
    cases u with
    | cons c u => simp [Dominated, toFn, Fin.forall_fin_succ, ih]

end ClassVector

/-- Row-major address of a category, used only as a semantic index. -/
def ClassVector.code {s : ℕ} : {n : ℕ} → ClassVector s n → Fin (s ^ n)
  | 0, .nil => ⟨0, by simp⟩
  | n + 1, .cons a b => ⟨a.val * s ^ n + b.code.val, by
      calc
        a.val * s ^ n + b.code.val < a.val * s ^ n + s ^ n :=
          Nat.add_lt_add_left b.code.isLt _
        _ = (a.val + 1) * s ^ n := by simp [Nat.add_mul]
        _ ≤ s * s ^ n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt a.isLt)
        _ = s ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩

/-- A stable identifier and the category used for searching.  Payloads belong
to the caller and are retrieved through the identifier. -/
structure PrefixRecord (Id : Type) (s n : ℕ) where
  id : Id
  category : ClassVector s n
  deriving Repr

/-- A fully materialized finite table, with exactly `s ^ n` leaves. -/
@[reducible] def FiniteTable (s : ℕ) (α : Type) : ℕ → Type
  | 0 => α
  | n + 1 => Vector (FiniteTable s α n) s

namespace FiniteTable

def tabulate {s : ℕ} {α : Type} : {n : ℕ} → (ClassVector s n → α) → FiniteTable s α n
  | 0, f => f .nil
  | _ + 1, f => Vector.ofFn fun a => tabulate fun b => f (.cons a b)

def lookup {s : ℕ} {α : Type} : {n : ℕ} → FiniteTable s α n → ClassVector s n → α
  | 0, t, .nil => t
  | _ + 1, t, .cons a b => lookup t[a.val] b

@[simp] theorem lookup_tabulate {s n : ℕ} {α : Type}
    (f : ClassVector s n → α) (b : ClassVector s n) :
    lookup (tabulate f) b = f b := by
  induction b with
  | nil => rfl
  | cons a b ih => simpa [tabulate, lookup] using ih (f := fun c => f (.cons a c))

def map {s : ℕ} {α β : Type} (f : α → β) : {n : ℕ} →
    FiniteTable s α n → FiniteTable s β n
  | 0, t => f t
  | _ + 1, t => Vector.map (map f) t

@[simp] theorem lookup_map {s n : ℕ} {α β : Type} (f : α → β)
    (t : FiniteTable s α n) (b : ClassVector s n) :
    lookup (map f t) b = f (lookup t b) := by
  induction b with
  | nil => rfl
  | cons a b ih => simpa [map, lookup] using ih (t := t[a.val])

def modify {s : ℕ} {α : Type} : {n : ℕ} →
    FiniteTable s α n → ClassVector s n → (α → α) → FiniteTable s α n
  | 0, t, .nil, f => f t
  | _ + 1, t, .cons a b, f => t.set a.val (modify t[a.val] b f)

@[simp] theorem lookup_modify {s n : ℕ} {α : Type}
    (t : FiniteTable s α n) (b c : ClassVector s n) (f : α → α) :
    lookup (modify t b f) c = if b = c then f (lookup t c) else lookup t c := by
  induction b with
  | nil => cases c; simp [modify, lookup]
  | cons a b ih =>
    cases c with
    | cons d c =>
      by_cases h : a = d
      · subst d
        simpa [modify, lookup] using ih (t := t[a.val]) (c := c)
      · have hv : a.val ≠ d.val := fun he => h (Fin.ext he)
        simp [modify, lookup, hv, h]

def zipWith {s : ℕ} {α β γ : Type} (f : α → β → γ) : {n : ℕ} →
    FiniteTable s α n → FiniteTable s β n → FiniteTable s γ n
  | 0, a, b => f a b
  | _ + 1, a, b => Vector.zipWith (zipWith f) a b

@[simp] theorem lookup_zipWith {s n : ℕ} {α β γ : Type} (f : α → β → γ)
    (a : FiniteTable s α n) (b : FiniteTable s β n) (v : ClassVector s n) :
    lookup (zipWith f a b) v = f (lookup a v) (lookup b v) := by
  induction v with
  | nil => rfl
  | cons c v ih => simpa [lookup, zipWith] using ih (a := a[c.val]) (b := b[c.val])

/-- Cellwise addition of two actual finite arrays. -/
def add {s n : ℕ} (a b : FiniteTable s ℕ n) : FiniteTable s ℕ n := zipWith (· + ·) a b

@[simp] theorem lookup_add {s n : ℕ} (a b : FiniteTable s ℕ n) (v : ClassVector s n) :
    lookup (add a b) v = lookup a v + lookup b v := lookup_zipWith _ _ _ _

def zero (s n : ℕ) : FiniteTable s ℕ n := tabulate fun _ => 0

@[simp] theorem lookup_zero {s n : ℕ} (v : ClassVector s n) : lookup (zero s n) v = 0 := by
  simp [zero]

/-- Materialize a row-major random-access array.  `lookup` is convenient for
proofs; a query against `flatten` pays one array read after address preparation. -/
def flatten {s : ℕ} {α : Type} : {n : ℕ} → FiniteTable s α n → Vector α (s ^ n)
  | 0, t => #v[t]
  | n + 1, t => (Vector.flatten (Vector.map flatten t)).cast (by
      simp [Nat.pow_succ, Nat.mul_comm])

@[simp] theorem getElem_flatten {s n : ℕ} {α : Type}
    (t : FiniteTable s α n) (v : ClassVector s n) :
    (flatten t)[v.code.val] = lookup t v := by
  induction v with
  | nil => simp [flatten, ClassVector.code, lookup]
  | @cons n a v ih =>
    have hdiv : (a.val * s ^ n + v.code.val) / s ^ n = a.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (lt_of_le_of_lt (Nat.zero_le _) v.code.isLt),
        Nat.div_eq_of_lt v.code.isLt, Nat.zero_add]
    have hmod : (a.val * s ^ n + v.code.val) % s ^ n = v.code.val := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt v.code.isLt]
    simpa [flatten, ClassVector.code, lookup, hdiv, hmod] using ih (t[a.val])

end FiniteTable

/-- Histogram construction processes the input list once and changes the one
leaf named by each record.  Every identifier at an occupied category is kept. -/
def histogram {Id : Type} {s n : ℕ} (records : List (PrefixRecord Id s n)) :
    FiniteTable s (List Id) n :=
  records.foldr (fun r t => FiniteTable.modify t r.category (r.id :: ·))
    (FiniteTable.tabulate fun _ => [])

theorem histogram_lookup {Id : Type} {s n : ℕ} (records : List (PrefixRecord Id s n))
    (b : ClassVector s n) :
    FiniteTable.lookup (histogram records) b =
      (records.filter fun r => r.category = b).map PrefixRecord.id := by
  induction records with
  | nil => simp [histogram]
  | cons r rs ih =>
    change FiniteTable.lookup (FiniteTable.modify (histogram rs) r.category (r.id :: ·)) b = _
    rw [FiniteTable.lookup_modify]
    by_cases h : r.category = b <;> simp [h, ih]

namespace FiniteTable

/-- A cumulative scan of a single coordinate.  The accumulator is a complete
table in the remaining coordinates; no category enumeration occurs in query. -/
def scanRows {s n : ℕ} (acc : FiniteTable s ℕ n) :
    List (FiniteTable s ℕ n) → List (FiniteTable s ℕ n)
  | [] => []
  | x :: xs => let next := add acc x; next :: scanRows next xs

@[simp] theorem length_scanRows {s n : ℕ} (acc : FiniteTable s ℕ n)
    (xs : List (FiniteTable s ℕ n)) : (scanRows acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [scanRows, ih]

/-- Inclusive prefix sums in the first coordinate.  `Vector.ofList` retains
the computed scan; subsequent lookup is a vector access. -/
def sumFirst {s n : ℕ} (t : FiniteTable s ℕ (n + 1)) : FiniteTable s ℕ (n + 1) :=
  (scanRows (zero s n) t.toList).toArray.toVector.cast (by simp)

/-- Prefix sums in all coordinates, in last-coordinate-first order. -/
def sumAll {s : ℕ} : {n : ℕ} → FiniteTable s ℕ n → FiniteTable s ℕ n
  | 0, t => t
  | _ + 1, t => sumFirst (Vector.map sumAll t)

/-- The paper's `T_k`: keep the first `k` coordinates exact, and take inclusive
prefix sums in all remaining coordinates.  `k ≥ n` returns the histogram. -/
def suffixSums {s : ℕ} : {n : ℕ} → ℕ → FiniteTable s ℕ n → FiniteTable s ℕ n
  | _, 0, t => sumAll t
  | 0, _ + 1, t => t
  | _ + 1, k + 1, t => Vector.map (suffixSums k) t

/-- Scalar semantics for the inclusive scan. -/
theorem lookup_scanRows {s n : ℕ} (acc : FiniteTable s ℕ n)
    (xs : List (FiniteTable s ℕ n)) (j : ℕ) (hj : j < xs.length)
    (v : ClassVector s n) :
    lookup ((scanRows acc xs)[j]'(by simpa using hj)) v =
      lookup acc v + ((xs.take (j + 1)).map fun t => lookup t v).sum := by
  induction xs generalizing acc j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [scanRows]
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      simpa [scanRows, List.take_succ_cons, Nat.add_assoc] using
        ih (add acc x) j hj'

theorem lookup_sumFirst {s n : ℕ} (t : FiniteTable s ℕ (n + 1))
    (a : Fin s) (v : ClassVector s n) :
    lookup (sumFirst t) (.cons a v) =
      ((t.toList.take (a.val + 1)).map fun r => lookup r v).sum := by
  simpa [sumFirst, lookup] using lookup_scanRows (zero s n) t.toList a.val
    (by simp) v

/-- A finite nested sum, used only as the specification of a dominance count. -/
def dominanceSum {s : ℕ} : {n : ℕ} → FiniteTable s ℕ n → ClassVector s n → ℕ
  | 0, t, .nil => t
  | _ + 1, t, .cons a v =>
      ((t.toList.take (a.val + 1)).map fun r => dominanceSum r v).sum

theorem lookup_sumAll {s n : ℕ} (t : FiniteTable s ℕ n) (u : ClassVector s n) :
    lookup (sumAll t) u = dominanceSum t u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [sumAll, lookup_sumFirst]
    simp only [dominanceSum, Vector.toList_map, ← List.map_take, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    exact ih r

/-- The mathematical right hand side of Eq. `prefix-table`. -/
def prefixCount {s : ℕ} : {n : ℕ} → ℕ → FiniteTable s ℕ n → ClassVector s n → ℕ
  | _, 0, t, u => dominanceSum t u
  | 0, _ + 1, t, .nil => t
  | _ + 1, k + 1, t, .cons a u => prefixCount k t[a.val] u

/-- Every stored layer is exactly the corresponding nested histogram sum. -/
theorem lookup_suffixSums {s n : ℕ} (k : ℕ) (t : FiniteTable s ℕ n)
    (u : ClassVector s n) : lookup (suffixSums k t) u = prefixCount k t u := by
  induction u generalizing k with
  | nil => cases k <;> rfl
  | cons a u ih =>
    cases k with
    | zero => exact lookup_sumAll t (.cons a u)
    | succ k => simpa [suffixSums, lookup, prefixCount] using ih k t[a.val]

end FiniteTable

/-- The recursive report specification.  This function is used in proofs;
the executable query below also checks cached counts and prunes zero branches. -/
def tableReport {Id : Type} {s : ℕ} : {n : ℕ} →
    FiniteTable s (List Id) n → ClassVector s n → List Id
  | 0, h, .nil => h
  | _ + 1, h, .cons a u =>
      (h.toList.take (a.val + 1)).flatMap fun r => tableReport r u

theorem length_tableReport {Id : Type} {s n : ℕ}
    (h : FiniteTable s (List Id) n) (u : ClassVector s n) :
    (tableReport h u).length =
      FiniteTable.dominanceSum (FiniteTable.map List.length h) u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [tableReport, List.length_flatMap, FiniteTable.map,
      FiniteTable.dominanceSum, Vector.toList_map, ← List.map_take, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    exact ih r

theorem mem_tableReport {Id : Type} {s n : ℕ}
    (h : FiniteTable s (List Id) n) (u : ClassVector s n) (id : Id) :
    id ∈ tableReport h u ↔
      ∃ b, ClassVector.Dominated b u ∧ id ∈ FiniteTable.lookup h b := by
  induction u with
  | nil =>
    constructor
    · intro hm; exact ⟨.nil, trivial, hm⟩
    · rintro ⟨b, _, hm⟩; cases b; exact hm
  | cons a u ih =>
    constructor
    · intro hm
      obtain ⟨r, hr, hi⟩ := List.mem_flatMap.mp hm
      obtain ⟨b, hb, hid⟩ := (ih r).mp hi
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      have hj' : j < s := by
        have ht : (h.toList.take (a.val + 1)).length ≤ h.toList.length :=
          List.length_take_le' _ _
        simpa using lt_of_lt_of_le hj ht
      refine ⟨.cons ⟨j, hj'⟩ b, ⟨?_, hb⟩, ?_⟩
      · change j ≤ a.val
        have ht : (h.toList.take (a.val + 1)).length ≤ a.val + 1 := List.length_take_le _ _
        omega
      · simpa [FiniteTable.lookup] using hid
    · rintro ⟨b, hb, hi⟩
      cases b with
      | cons b v =>
        obtain ⟨ha, hv⟩ := hb
        apply List.mem_flatMap.mpr
        refine ⟨h[b.val], ?_, (ih _).mpr ⟨v, hv, hi⟩⟩
        apply List.mem_iff_getElem.mpr
        have hb : b.val < (h.toList.take (a.val + 1)).length := by
          simp only [List.length_take, Vector.length_toList]
          exact lt_min (by omega) b.isLt
        exact ⟨b.val, hb, by simp⟩

/-- A materialized query tree.  At a node, the count table is indexed only by
the remaining upper bounds.  It is stored once, before any query starts. -/
@[reducible] def QueryTree (Id : Type) (s : ℕ) : ℕ → Type
  | 0 => List Id
  | n + 1 => FiniteTable s ℕ (n + 1) × Vector (QueryTree Id s n) s

def buildQueryTree {Id : Type} {s : ℕ} : {n : ℕ} →
    FiniteTable s (List Id) n → QueryTree Id s n
  | 0, h => h
  | _ + 1, h => (FiniteTable.sumAll (FiniteTable.map List.length h),
      Vector.map buildQueryTree h)

namespace QueryTree

/-- One initial count test, followed by at most `s` allowed child visits at
each positive branch.  Leaf identifiers are returned directly, without a scan
of the input records or of the remaining category table. -/
def query {Id : Type} {s : ℕ} : {n : ℕ} → QueryTree Id s n → ClassVector s n → List Id
  | 0, ids, .nil => if ids.length = 0 then [] else ids
  | _ + 1, (counts, children), .cons a u =>
      if FiniteTable.lookup counts (.cons a u) = 0 then []
      else (children.toList.take (a.val + 1)).flatMap fun c => query c u

end QueryTree

/-- Cached dominance counts make pruning complete: discarding a zero branch
discards exactly a branch whose report list is empty. -/
theorem query_buildQueryTree {Id : Type} {s n : ℕ}
    (h : FiniteTable s (List Id) n) (u : ClassVector s n) :
    (buildQueryTree h).query u = tableReport h u := by
  induction u with
  | nil => simp [buildQueryTree, QueryTree.query, tableReport]
  | cons a u ih =>
    rw [buildQueryTree, QueryTree.query, FiniteTable.lookup_sumAll]
    by_cases hz : FiniteTable.dominanceSum (FiniteTable.map List.length h) (.cons a u) = 0
    · rw [ite_eq_left hz]
      have he := length_tableReport h (.cons a u)
      exact (List.eq_nil_of_length_eq_zero (he.trans hz)).symm
    · rw [ite_eq_right hz]
      simp only [tableReport, Vector.toList_map, ← List.map_take, List.flatMap_map]
      exact congrArg (fun f => (h.toList.take (a.val + 1)).flatMap f) (funext ih)

/-- User-facing query: build once, then issue any number of upper-bound
queries against the same finite tree. -/
def buildRecordQueryTree {Id : Type} {s n : ℕ} (records : List (PrefixRecord Id s n)) :
    QueryTree Id s n := buildQueryTree (histogram records)

theorem query_mem_iff {Id : Type} {s n : ℕ} (records : List (PrefixRecord Id s n))
    (u : ClassVector s n) (id : Id) :
    id ∈ (buildRecordQueryTree records).query u ↔
      ∃ r ∈ records, r.id = id ∧ ClassVector.Dominated r.category u := by
  rw [buildRecordQueryTree, query_buildQueryTree, mem_tableReport]
  constructor
  · rintro ⟨b, hb, hi⟩
    rw [histogram_lookup] at hi
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hi
    obtain ⟨hr, hc⟩ := List.mem_filter.mp hr
    exact ⟨r, hr, he, by simpa only [of_decide_eq_true hc] using hb⟩
  · rintro ⟨r, hr, hi, hd⟩
    refine ⟨r.category, hd, ?_⟩
    rw [histogram_lookup]
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp⟩, hi⟩

theorem tableReport_nodup {Id : Type} {s n : ℕ}
    (h : FiniteTable s (List Id) n) (u : ClassVector s n)
    (localNodup : ∀ b, (FiniteTable.lookup h b).Nodup)
    (separate : ∀ b c id, id ∈ FiniteTable.lookup h b →
      id ∈ FiniteTable.lookup h c → b = c) :
    (tableReport h u).Nodup := by
  induction u with
  | nil => exact localNodup .nil
  | cons a u ih =>
    apply List.nodup_flatMap.mpr
    constructor
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      have hj' : j < s := by simpa using lt_of_lt_of_le hj (List.length_take_le' _ _)
      apply ih
      · intro b
        simpa [FiniteTable.lookup] using localNodup (.cons ⟨j, hj'⟩ b)
      · intro b c id hb hc
        have he := separate (.cons ⟨j, hj'⟩ b) (.cons ⟨j, hj'⟩ c) id
          (by simpa [FiniteTable.lookup] using hb) (by simpa [FiniteTable.lookup] using hc)
        exact (ClassVector.cons.inj he).2
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      have hi' : i < s := by simpa using lt_of_lt_of_le hi (List.length_take_le' _ _)
      have hj' : j < s := by simpa using lt_of_lt_of_le hj (List.length_take_le' _ _)
      apply List.disjoint_left.mpr
      intro id hbi hcj
      obtain ⟨b, _, hb⟩ := (mem_tableReport _ u id).mp hbi
      obtain ⟨c, _, hc⟩ := (mem_tableReport _ u id).mp hcj
      have he := separate (.cons ⟨i, hi'⟩ b) (.cons ⟨j, hj'⟩ c) id
        (by simpa [FiniteTable.lookup] using hb) (by simpa [FiniteTable.lookup] using hc)
      have hij' : i = j := congrArg Fin.val (ClassVector.cons.inj he).1
      omega

/-- IDs are reported at most once when input IDs are unique.  There is no
restriction on the number of records having the same category. -/
theorem query_nodup {Id : Type} {s n : ℕ} (records : List (PrefixRecord Id s n))
    (u : ClassVector s n) (uniqueIds : (records.map PrefixRecord.id).Nodup) :
    ((buildRecordQueryTree records).query u).Nodup := by
  rw [buildRecordQueryTree, query_buildQueryTree]
  apply tableReport_nodup
  · intro b
    rw [histogram_lookup]
    exact uniqueIds.sublist (List.Sublist.map _ List.filter_sublist)
  · intro b c id hb hc
    rw [histogram_lookup] at hb hc
    obtain ⟨r, hr, hrid⟩ := List.mem_map.mp hb
    obtain ⟨t, ht, htid⟩ := List.mem_map.mp hc
    obtain ⟨hr, hrb⟩ := List.mem_filter.mp hr
    obtain ⟨ht, htc⟩ := List.mem_filter.mp ht
    have hrt : r = t := List.inj_on_of_nodup_map uniqueIds hr ht (hrid.trans htid.symm)
    exact (of_decide_eq_true hrb).symm.trans
      ((congrArg PrefixRecord.category hrt).trans (of_decide_eq_true htc))

/-- Soundness and completeness in the form used by pair-search clients. -/
theorem query_correct {Id : Type} {s n : ℕ} (records : List (PrefixRecord Id s n))
    (u : ClassVector s n) (uniqueIds : (records.map PrefixRecord.id).Nodup) :
    ((buildRecordQueryTree records).query u).Nodup ∧
      ∀ id, id ∈ (buildRecordQueryTree records).query u ↔
        ∃ r ∈ records, r.id = id ∧ ClassVector.Dominated r.category u :=
  ⟨query_nodup records u uniqueIds, query_mem_iff records u⟩

/-- Cached row-major suffix addresses.  The preparation algorithm computes
the powers and addresses bottom-up, so it does not re-encode the upper vector
at every visited prefix. -/
inductive PreparedBounds (s : ℕ) : ℕ → Type
  | nil : PreparedBounds s 0
  | cons {n : ℕ} (head : Fin s) (capacity : ℕ) (capacity_eq : capacity = s ^ (n + 1))
      (address : Fin (s ^ (n + 1))) (tail : PreparedBounds s n) : PreparedBounds s (n + 1)

namespace PreparedBounds

def capacity {s : ℕ} : {n : ℕ} → PreparedBounds s n → ℕ
  | 0, .nil => 1
  | _ + 1, .cons _ size _ _ _ => size

theorem capacity_correct {s n : ℕ} (b : PreparedBounds s n) : b.capacity = s ^ n := by
  cases b with
  | nil => rfl
  | cons a size he address tail => exact he

def address {s : ℕ} : {n : ℕ} → PreparedBounds s n → Fin (s ^ n)
  | 0, .nil => ⟨0, by simp⟩
  | _ + 1, .cons _ _ _ code _ => code

def prepare {s : ℕ} : {n : ℕ} → ClassVector s n → PreparedBounds s n
  | 0, .nil => .nil
  | n + 1, .cons a u =>
      let tail := prepare u
      .cons a (s * tail.capacity) (by rw [capacity_correct, Nat.pow_succ, Nat.mul_comm])
        ⟨a.val * tail.capacity + tail.address.val, by
          rw [capacity_correct]
          calc
            a.val * s ^ n + tail.address.val < a.val * s ^ n + s ^ n :=
              Nat.add_lt_add_left tail.address.isLt _
            _ = (a.val + 1) * s ^ n := by simp [Nat.add_mul]
            _ ≤ s * s ^ n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt a.isLt)
            _ = s ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩ tail

@[simp] theorem address_prepare {s n : ℕ} (u : ClassVector s n) :
    (prepare u).address = u.code := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    apply Fin.ext
    change a.val * (prepare u).capacity + (prepare u).address.val =
      a.val * s ^ _ + u.code.val
    rw [capacity_correct, ih]

end PreparedBounds

/-- Random-access version of the query tree.  Each count table has one flat
array per prefix.  At every depth, all nodes together have `s ^ n` count cells.
Unlike recursive `FiniteTable.lookup`, one cached count read is independent of
the remaining dimension. -/
@[reducible] def PackedQueryTree (Id : Type) (s : ℕ) : ℕ → Type
  | 0 => List Id
  | n + 1 => Vector ℕ (s ^ (n + 1)) × Vector (PackedQueryTree Id s n) s

def buildPackedQueryTree {Id : Type} {s : ℕ} : {n : ℕ} →
    FiniteTable s (List Id) n → PackedQueryTree Id s n
  | 0, h => h
  | _ + 1, h => (FiniteTable.flatten (FiniteTable.sumAll (FiniteTable.map List.length h)),
      Vector.map buildPackedQueryTree h)

namespace PackedQueryTree

/-- After bounds preparation, each invocation makes one cached count read.
Only positive nodes scan their at most `s` permitted children. -/
def queryPrepared {Id : Type} {s : ℕ} : {n : ℕ} →
    PackedQueryTree Id s n → PreparedBounds s n → List Id
  | 0, ids, .nil => if ids.length = 0 then [] else ids
  | _ + 1, (counts, children), .cons a _ _ code tail =>
      if counts[code.val] = 0 then []
      else (children.toList.take (a.val + 1)).flatMap fun c => queryPrepared c tail

def query {Id : Type} {s n : ℕ} (t : PackedQueryTree Id s n) (u : ClassVector s n) : List Id :=
  queryPrepared t (PreparedBounds.prepare u)

end PackedQueryTree

theorem query_buildPackedQueryTree {Id : Type} {s n : ℕ}
    (h : FiniteTable s (List Id) n) (u : ClassVector s n) :
    (buildPackedQueryTree h).query u = tableReport h u := by
  induction u with
  | nil => simp [buildPackedQueryTree, PackedQueryTree.query,
      PackedQueryTree.queryPrepared, PreparedBounds.prepare, tableReport]
  | cons a u ih =>
    change (if (FiniteTable.flatten
        (FiniteTable.sumAll (FiniteTable.map List.length h)))[
          (PreparedBounds.prepare (.cons a u)).address.val] = 0 then [] else
        ((Vector.map buildPackedQueryTree h).toList.take (a.val + 1)).flatMap
          (fun c => PackedQueryTree.queryPrepared c (PreparedBounds.prepare u))) = _
    simp only [PreparedBounds.address_prepare, FiniteTable.getElem_flatten,
      FiniteTable.lookup_sumAll]
    by_cases hz : FiniteTable.dominanceSum (FiniteTable.map List.length h) (.cons a u) = 0
    · rw [ite_eq_left hz]
      exact (List.eq_nil_of_length_eq_zero ((length_tableReport h (.cons a u)).trans hz)).symm
    · rw [ite_eq_right hz]
      simp only [tableReport, Vector.toList_map, ← List.map_take, List.flatMap_map]
      exact congrArg (fun f => (h.toList.take (a.val + 1)).flatMap f) (funext ih)

def buildPackedRecordQueryTree {Id : Type} {s n : ℕ} (records : List (PrefixRecord Id s n)) :
    PackedQueryTree Id s n := buildPackedQueryTree (histogram records)

theorem packedQuery_eq_query {Id : Type} {s n : ℕ}
    (records : List (PrefixRecord Id s n)) (u : ClassVector s n) :
    (buildPackedRecordQueryTree records).query u =
      (buildRecordQueryTree records).query u := by
  rw [buildPackedRecordQueryTree, buildRecordQueryTree, query_buildPackedQueryTree,
    query_buildQueryTree]

theorem packedQuery_correct {Id : Type} {s n : ℕ}
    (records : List (PrefixRecord Id s n)) (u : ClassVector s n)
    (uniqueIds : (records.map PrefixRecord.id).Nodup) :
    ((buildPackedRecordQueryTree records).query u).Nodup ∧
      ∀ id, id ∈ (buildPackedRecordQueryTree records).query u ↔
        ∃ r ∈ records, r.id = id ∧ ClassVector.Dominated r.category u := by
  rw [packedQuery_eq_query]
  exact query_correct records u uniqueIds

/-! ## An actual, uniform, strided coordinate-scan program

The program below performs one inclusive coordinate scan in place. Its code is
independent of the alphabet size, dimension, stride and stored counts. These
parameters are read from charged memory, so this is also useful for a caller
which iterates through the columns of a row-major table. The outer coordinate
and layer loops, and histogram/identifier construction, remain separate caller
obligations.
-/

namespace BuildMachine

open Algorithm

noncomputable section

end

end BuildMachine

end LinftySVP.Search

/-!
## Fixed runtime histogram and occurrence chains

This first build phase is a single source loop, with no input-dependent code
generation. Categories enter as their row-major codes. Its two bucket arrays
contain counts and tagged occurrence indices; a third array stores links.
The immutable ID array belongs to the caller: an index identifies precisely
one occurrence, even when its category or value agrees with another one.
-/

noncomputable section

namespace LinftySVP.Search.RuntimeBuild

open Algorithm Algorithm.Structured

/-- Semantic bucket counts after the first `i` occurrence insertions. The
recursion is proof metadata for the actual loop and is never a RAM leaf. -/
def countAt {C M : ℕ} (cats : Fin M → Fin C) : ℕ → Fin C → ℕ
  | 0, _ => 0
  | i + 1, b => countAt cats i b + if h : i < M then if cats ⟨i, h⟩ = b then 1 else 0 else 0

theorem countAt_succ {C M : ℕ} (cats : Fin M → Fin C) (i : Fin M) (b : Fin C) :
    countAt cats (i.val + 1) b = countAt cats i.val b + if cats i = b then 1 else 0 := by
  simp [countAt, i.isLt]

theorem countAt_le {C M : ℕ} (cats : Fin M → Fin C) (i : ℕ) (b : Fin C) :
    countAt cats i b ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [countAt]; split_ifs <;> omega

theorem countAt_eq_count_take {C M : ℕ} (cats : Fin M → Fin C) (i : ℕ)
    (hi : i ≤ M) (b : Fin C) :
    countAt cats i b = ((List.ofFn cats).take i).count b := by
  induction i with
  | zero => simp [countAt]
  | succ i ih =>
    have hil : i < M := by omega
    rw [countAt, dif_pos hil, ih (by omega),
      List.take_succ_eq_append_getElem (by simpa using hil), List.count_append]
    simp [List.getElem_ofFn, List.count_cons, List.count_nil, beq_iff_eq]

/-- The finished histogram counts the actual input occurrences, including
multiple occurrences with an identical category. -/
theorem countAt_final {C M : ℕ} (cats : Fin M → Fin C) (b : Fin C) :
    countAt cats M b = ((List.ofFn cats).filter (fun c => c = b)).length := by
  rw [countAt_eq_count_take cats M le_rfl]
  have ht : (List.ofFn cats).take M = List.ofFn cats :=
    List.take_of_length_le (by simp)
  rw [ht, List.count_eq_length_filter]
  congr 2

end LinftySVP.Search.RuntimeBuild

end

noncomputable section

namespace LinftySVP.Search.RuntimePrefix

open Algorithm Algorithm.Structured

/-- Prefixing one row-major coordinate. Only strictly earlier addresses are
used. This mathematical value is the specification of the runtime pass. -/
def coordinateValue (s stride : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : 0 < stride ∧ 0 < (a / stride) % s then
    f a + coordinateValue s stride f (a - stride)
  else f a
termination_by a
decreasing_by
  have ha : 0 < a := by
    by_contra hz
    have : a = 0 := by omega
    simp_all
  exact Nat.sub_lt ha h.1

theorem coordinateValue_zero (s stride : ℕ) (f : ℕ → ℕ) (a : ℕ)
    (h : (a / stride) % s = 0) : coordinateValue s stride f a = f a := by
  rw [coordinateValue]
  simp [h]

theorem coordinateValue_positive (s stride : ℕ) (f : ℕ → ℕ) (a : ℕ)
    (hd : 0 < stride) (h : 0 < (a / stride) % s) :
    coordinateValue s stride f a = f a + coordinateValue s stride f (a - stride) := by
  rw [coordinateValue, dif_pos ⟨hd, h⟩]

theorem stride_le_index (s stride a : ℕ) (h : 0 < (a / stride) % s) : stride ≤ a := by
  by_contra hn
  have hl : a < stride := by omega
  simpa [Nat.div_eq_of_lt hl] using h

end LinftySVP.Search.RuntimePrefix

end
