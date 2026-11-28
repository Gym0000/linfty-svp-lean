import LinftySVP.Layered.Impl.ReduceBasis.MVStableOrder

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort

abbrev Key := ℚ × ℤ
def mergeRuns : List (List Key) → List (List Key)
  | [] => []
  | [a] => [a]
  | a::b::rs => meld a b :: mergeRuns rs

def reduceRuns (rs : List (List Key)) := rs.foldr meld []
def Proper (w : ℕ) : List (List Key) → Prop
  | [] => True
  | a::rs => (0<a.length ∧ a.length≤w ∧ (rs≠[] → a.length=w)) ∧ Proper w rs

@[simp] theorem merge_length (a b : List Key) : (meld a b).length=a.length+b.length := by simp [meld]
@[simp] theorem mergeRuns_empty {rs : List (List Key)} : mergeRuns rs=[] ↔ rs=[] := by
  cases rs with
  | nil => simp [mergeRuns]
  | cons a rs => cases rs <;> simp [mergeRuns]

theorem mergeRuns_length (rs : List (List Key)) : (mergeRuns rs).flatten.length=rs.flatten.length := by
  match rs with
  | [] => rfl
  | [x] => rfl
  | x::y::xs => simp [mergeRuns,mergeRuns_length xs,Nat.add_assoc]

theorem preserved (rs : List (List Key)) : reduceRuns (mergeRuns rs)=reduceRuns rs := by
  match rs with
  | [] => rfl
  | [x] => rfl
  | x::y::xs => change meld (meld x y) (reduceRuns (mergeRuns xs))=meld x (meld y (reduceRuns xs)); rw [preserved xs,meld_assoc]

theorem Proper.paired {w : ℕ} (rs : List (List Key)) (h : Proper w rs) : Proper (w+w) (mergeRuns rs) := by
  match rs with
  | [] => trivial
  | [x] =>
    obtain ⟨⟨hx,wx,_⟩,_⟩ := h
    exact ⟨⟨hx,by omega,by simp⟩,trivial⟩
  | x::y::xs =>
    obtain ⟨⟨hx,wx,fullX⟩,⟨hy,wy,fullY⟩,good⟩ := h
    refine ⟨⟨by simp; omega,by simp; omega,?_⟩,Proper.paired xs good⟩
    intro ne
    simp [fullY (fun h => ne (mergeRuns_empty.mpr h)),fullX (by simp)]

theorem Proper.closed {w} (rs : List (List Key)) (h : Proper w rs) (small : rs.flatten.length≤w) :
    reduceRuns rs=rs.flatten := by
  cases rs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => simp [reduceRuns,meld]
    | cons b bs =>
      obtain ⟨⟨_,_,le⟩,⟨pos,_,_⟩,_⟩ := h
      have eq := le (by simp)
      simp only [List.flatten_cons,List.length_append] at small
      omega

def singles (xs : List Key) := xs.map (fun x => [x])
@[simp] theorem singles_flatten (xs : List Key) : (singles xs).flatten=xs := by induction xs <;> simp_all [singles]
theorem singles_proper (xs : List Key) : Proper 1 (singles xs) := by induction xs <;> simp_all [singles,Proper]
theorem singleton_order (xs : List Key) : reduceRuns (singles xs)=xs.mergeSort order := by
  rw [sort_eq_fold]
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (meld [x]) ih

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
