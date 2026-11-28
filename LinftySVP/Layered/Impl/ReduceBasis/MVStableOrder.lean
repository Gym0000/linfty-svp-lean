import LinftySVP.Layered.Impl.ReduceBasis.MVStableSort
import LinftySVP.Layered.Proofs.C5.Voronoi

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort

def order {α : Type} (x y : ℚ × α) := decide (x.1 ≤ y.1)
def meld {α : Type} (xs ys : List (ℚ × α)) := xs.merge ys order

/-- At each head comparison the left argument wins equality. This makes the
merge associative even for arbitrary payloads with identical rational keys. -/
theorem meld_assoc {α : Type} (xs ys zs : List (ℚ × α)) : meld (meld xs ys) zs=meld xs (meld ys zs) := by
  induction xs generalizing ys zs with
  | nil => simp [meld]
  | cons x xs hx =>
    induction ys generalizing zs with
    | nil => simp [meld]
    | cons y ys hy =>
      induction zs with
      | nil => simp [meld]
      | cons z zs hz =>
        have left := congrArg (List.cons x) (hx (y::ys) (z::zs))
        have middle := congrArg (List.cons y) (hy (z::zs))
        by_cases xy : x.1 ≤ y.1 <;> by_cases xz : x.1 ≤ z.1 <;> by_cases yz : y.1 ≤ z.1
        all_goals
          first
          | exact False.elim (by linarith)
          | simpa [meld,List.cons_merge_cons,order,xy,xz,yz] using left
          | simpa [meld,List.cons_merge_cons,order,xy,xz,yz] using middle
          | simpa [meld,List.cons_merge_cons,order,xy,xz,yz] using congrArg (List.cons z) hz

def foldSort {α : Type} (xs : List (ℚ × α)) := xs.foldr (fun x ys => meld [x] ys) []
theorem fold_append {α : Type} (xs ys : List (ℚ × α)) : foldSort (xs++ys)=meld (foldSort xs) (foldSort ys) := by
  induction xs with
  | nil => simp [foldSort,meld]
  | cons x xs ih =>
    change meld [x] (foldSort (xs++ys))=meld (meld [x] (foldSort xs)) (foldSort ys)
    rw [ih,meld_assoc]

theorem sort_eq_fold {α : Type} (xs : List (ℚ × α)) : xs.mergeSort order=foldSort xs := by
  apply List.mergeSort.induct (motive := fun l _ => l.mergeSort order=foldSort l) (le := @order α)
  · intro; simp [foldSort]
  · intros; simp [foldSort,meld]
  · intro a b l _ halves _ _ left right
    rw [List.mergeSort]
    change meld _ _ = _
    rw [left,right,← fold_append,List.MergeSort.Internal.splitInTwo_fst_append_splitInTwo_snd]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
