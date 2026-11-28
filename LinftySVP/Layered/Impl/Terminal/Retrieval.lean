import LinftySVP.Layered.Main.Model

/-! Binary prefix-count descent and light-group streaming in frozen report order. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Retrieval
open Search Search.Terminal Moments

variable {ι α : Type}

def count : {n : ℕ} → PackedQueryTree ι 2 n → ClassVector 2 n → ℕ
  | 0, ids, .nil => ids.length
  | _+1, (counts,_), u@(.cons _ _) => counts[u.code.val]

theorem count_build {n : ℕ} (t : FiniteTable 2 (List ι) n) (u : ClassVector 2 n) :
    count (buildPackedQueryTree t) u = (tableReport t u).length := by
  cases u with
  | nil => rfl
  | cons a u =>
    simpa only [count,buildPackedQueryTree,FiniteTable.getElem_flatten,FiniteTable.lookup_sumAll]
      using (length_tableReport t (.cons a u)).symm

/-- A zero query digit permits only the first child. A one digit permits both
in class order. The leaf indexes the stable list of original occurrence IDs. -/
def select : {n : ℕ} → PackedQueryTree ι 2 n → ClassVector 2 n → ℕ → Option ι
  | 0, ids, .nil, k => ids[k]?
  | _+1, (_,children), .cons a u, k =>
    let c := count children[0] u
    if k < c then select children[0] u k
    else if a.val = 0 then none else select children[1] u (k-c)

private theorem twoRows {γ : Type} (v : Vector γ 2) : v.toList = [v[0],v[1]] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have h : i < 2 := by simpa using hi
  interval_cases i <;> rfl

private theorem report_cons {n : ℕ} (t : FiniteTable 2 (List ι) (n+1))
    (a : Fin 2) (u : ClassVector 2 n) :
    tableReport t (.cons a u) =
      tableReport t[0] u ++ (if a.val = 0 then [] else tableReport t[1] u) := by
  rw [tableReport,twoRows]
  fin_cases a <;> simp

theorem select_build {n : ℕ} (t : FiniteTable 2 (List ι) n) (u : ClassVector 2 n) (k : ℕ) :
    select (buildPackedQueryTree t) u k = (tableReport t u)[k]? := by
  induction u generalizing k with
  | nil => rfl
  | cons a u ih =>
    simp only [select,buildPackedQueryTree,Vector.getElem_map,count_build,ih,report_cons]
    by_cases hk : k < (tableReport t[0] u).length
    · rw [ite_eq_left hk, List.getElem?_append_left hk]
    · rw [ite_eq_right hk, List.getElem?_append_right (by omega)]
      split <;> rfl

end LinftySVP.Layered.Main.Impl.Terminal.Retrieval
