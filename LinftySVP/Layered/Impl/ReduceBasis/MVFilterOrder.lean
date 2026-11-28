import LinftySVP.Layered.Impl.ReduceBasis.MVFilterKeysShape

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel

structure Tag (d : ℕ) where
  score : ℚ
  ptr : ℕ
  coeff : Coeff d
def Tag.key {d} (t : Tag d) : Sort.Key := (t.score,t.ptr)
def Tag.value {d} (t : Tag d) : Scored d := (t.score,t.coeff)
def tagOrder {d} (x y : Tag d) := decide (x.score≤y.score)
def tags {m d} (B : Mat m d) (a : ℕ) (L : List (Coeff d)) : List (Tag d) :=
  L.mapIdx fun i z => ⟨C5.score B 0 z,a+i*d,z⟩
def inOrder {m d} (B : Mat m d) (a : ℕ) (L : List (Coeff d)) := (tags B a L).mergeSort tagOrder

theorem tags_keys {m d} (B : Mat m d) (a : ℕ) (L : List (Coeff d)) : (tags B a L).map Tag.key=refs B a L := by
  apply List.ext_getElem
  · simp [tags,refs]
  · intro i hi h; simp [tags,Tag.key,refs]
theorem tags_values {m d} (B : Mat m d) (a : ℕ) (L : List (Coeff d)) : (tags B a L).map Tag.value=L.map (keyed B) := by
  apply List.ext_getElem
  · simp [tags]
  · intro i hi h; simp [tags,Tag.value,keyed]
theorem sorted_keys {m d} (B : Mat m d) (a : ℕ) (L : List (Coeff d)) : (inOrder B a L).map Tag.key=(refs B a L).mergeSort Sort.order := by
  rw [inOrder,List.map_mergeSort (r := tagOrder) (s := Sort.order) (f := Tag.key) (l := tags B a L) (fun _ _ _ _ => rfl),tags_keys]
theorem sorted_values {m d} (B : Mat m d) (a : ℕ) (L : List (Coeff d)) : (inOrder B a L).map Tag.value=(L.map (keyed B)).mergeSort order := by
  rw [inOrder,List.map_mergeSort (r := tagOrder) (s := order) (f := Tag.value) (l := tags B a L) (fun _ _ _ _ => rfl),tags_values]

theorem Tag.source {m d} (B : Mat m d) (a : ℕ) (L : List (Coeff d)) (t : Tag d) (mem : t∈inOrder B a L) :
    ∃ i : Fin L.length, t=⟨C5.score B 0 L[i],a+i.val*d,L[i]⟩ := by
  obtain ⟨idx,bound,eq⟩ := List.mem_iff_getElem.mp (by simpa [inOrder] using mem)
  refine ⟨⟨idx,(by simpa [tags] using bound)⟩,?_⟩
  simpa [tags] using eq.symm

theorem Tag.read {m d v a} (B : Mat m d) (L : List (Coeff d)) (s : Packed v a L) (t : Tag d) (mem : t∈inOrder B a L) :
    a≤t.ptr ∧ t.ptr+d≤a+L.length*d ∧ t.score=C5.score B 0 t.coeff ∧ CoeffAt v t.ptr t.coeff := by
  obtain ⟨i,rfl⟩ := t.source B a L mem
  have le := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at le
  exact ⟨Nat.le_add_right ..,by dsimp; omega,rfl,s i⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
