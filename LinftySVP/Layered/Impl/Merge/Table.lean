import LinftySVP.Layered.Impl.Kit

/-! Random access by report number in the cached ternary prefix table.
A leaf holds occurrence IDs in insertion order. The rank is relative to the
current node's reports, including when two occurrences carry equal vectors. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge
open Search Search.InternalWork Moments
open scoped Classical

namespace Table
variable {ι : Type}

/-- One word lookup at the node's prepared suffix address. -/
def count : {n : ℕ} → PackedQueryTree ι 3 n → ClassVector 3 n → ℕ
  | 0, ids, .nil => ids.length
  | _+1, (counts,_), bound@(.cons _ _) => counts[bound.code.val]

theorem count_build {n} (h : FiniteTable 3 (List ι) n) (u : ClassVector 3 n) :
    count (buildPackedQueryTree h) u = (tableReport h u).length := by
  cases u with
  | nil => rfl
  | cons a u =>
    simpa only [count, buildPackedQueryTree, FiniteTable.getElem_flatten,
      FiniteTable.lookup_sumAll] using (length_tableReport h (.cons a u)).symm

/-- Inspect up to two child counts. The third interval takes all remaining
ranks. The caller checks its rank against the count at the root. -/
def child (k c₀ c₁ : ℕ) : Fin 3 × ℕ :=
  if k < c₀ then (0,k) else if k < c₀+c₁ then (1,k-c₀) else (2,k-(c₀+c₁))

def select : {n : ℕ} → PackedQueryTree ι 3 n → ClassVector 3 n → ℕ → Option ι
  | 0, ids, .nil, k => ids[k]?
  | _+1, (_,children), .cons _ u, k =>
    let next := child k (count children[0] u) (count children[1] u)
    select children[next.1.val] u next.2

private theorem threeRows {γ : Type} (v : Vector γ 3) : v.toList = [v[0],v[1],v[2]] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have : i < 3 := by simpa using hi
  interval_cases i <;> rfl

private theorem report_cons {n} (h : FiniteTable 3 (List ι) (n+1))
    (a : Fin 3) (u : ClassVector 3 n) :
    tableReport h (.cons a u) =
      (tableReport h[0] u ++ (if 1 ≤ a.val then tableReport h[1] u else []) ++
        (if 2 ≤ a.val then tableReport h[2] u else [])) := by
  rw [tableReport, threeRows]
  fin_cases a <;> simp

private theorem get_report_child {γ : Type} (x y z : List γ) (a : Fin 3) (k : ℕ)
    (hk : k < (x ++ (if 1 ≤ a.val then y else []) ++ (if 2 ≤ a.val then z else [])).length) :
    (let next := child k x.length y.length
     ([x,y,z][next.1.val]'(by simp))[next.2]?) =
      (x ++ (if 1 ≤ a.val then y else []) ++ (if 2 ≤ a.val then z else []))[k]? := by
  by_cases hx : k < x.length
  · rw [child,ite_eq_left hx]
    fin_cases a <;> simp [hx,List.getElem?_append,show k < x.length + y.length by omega]
  by_cases hy : k < x.length+y.length
  · rw [child,ite_eq_right hx,ite_eq_left hy]
    fin_cases a
    · simp at hk; omega
    · change y[k-x.length]? = ((x ++ y) ++ [])[k]?
      rw [List.append_nil,List.getElem?_append_right (by omega)]
    · change y[k-x.length]? = ((x ++ y) ++ z)[k]?
      rw [List.getElem?_append_left (by simpa using hy),List.getElem?_append_right (by omega)]
  · rw [child,ite_eq_right hx,ite_eq_right hy]
    fin_cases a
    · simp at hk; omega
    · simp at hk; omega
    · change z[k-(x.length+y.length)]? = ((x ++ y) ++ z)[k]?
      rw [List.getElem?_append_right (by simp; omega),List.length_append]

theorem select_build {n} (h : FiniteTable 3 (List ι) n) (u : ClassVector 3 n)
    (k : ℕ) (hk : k < (tableReport h u).length) :
    select (buildPackedQueryTree h) u k = (tableReport h u)[k]? := by
  induction u generalizing k with
  | nil => rfl
  | cons a u ih =>
    let q (i : Fin 3) := tableReport h[i.val] u
    let next := child k (q 0).length (q 1).length
    rw [report_cons] at hk ⊢
    have inside : next.2 < (q next.1).length := by
      by_cases hx : k < (q 0).length
      · simp [next,child,hx]
      by_cases hy : k < (q 0).length + (q 1).length
      · simp only [next,child,hx,hy,ite_false,ite_true]
        omega
      · change k < ((q 0 ++ (if 1 ≤ a.val then q 1 else []) ++
            (if 2 ≤ a.val then q 2 else []))).length at hk
        simp only [next,child,hx,hy,ite_false]
        split at hk <;> split at hk <;> simp only [List.length_append,List.length_nil] at hk <;> omega
    simp only [select,buildPackedQueryTree,Vector.getElem_map,count_build]
    change select (buildPackedQueryTree h[next.1.val]) u next.2 = _
    rw [ih _ _ inside]
    have item := get_report_child (q 0) (q 1) (q 2) a k hk
    have eqn : [q 0,q 1,q 2][next.1.val]'(by simp) = q next.1 := by
      generalize next.1 = i
      fin_cases i <;> rfl
    change [q 0,q 1,q 2][next.1.val][next.2]? = _ at item
    rw [eqn] at item
    exact item

def lookup {n} (t : PackedQueryTree ι 3 n) (u : ClassVector 3 n) (k : ℕ) : Option ι :=
  if k < count t u then select t u k else none

/-- Equality at every report number, including the first number past the end. -/
theorem lookup_build {n} (h : FiniteTable 3 (List ι) n) (u : ClassVector 3 n) (k : ℕ) :
    lookup (buildPackedQueryTree h) u k = ((buildPackedQueryTree h).query u)[k]? := by
  rw [lookup,count_build,query_buildPackedQueryTree]
  split
  · exact select_build _ _ _ ‹_›
  · exact (List.getElem?_eq_none (by omega)).symm

theorem occurrence_count {α : Type} {n} (R : OccurrenceList α)
    (category : α → Fin n → Fin 3) (x : α) :
    count (occurrenceTable R category) (queryBounds category x) =
      (queryIds R category x).length := by
  simp only [queryIds,occurrenceTable,buildPackedRecordQueryTree,count_build,query_buildPackedQueryTree]

theorem occurrence_lookup {α : Type} {n} (R : OccurrenceList α)
    (category : α → Fin n → Fin 3) (x : α) (k : ℕ) :
    lookup (occurrenceTable R category) (queryBounds category x) k = (queryIds R category x)[k]? :=
  lookup_build _ _ _

end Table
end LinftySVP.Layered.Main.Impl.Merge
