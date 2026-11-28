import LinftySVP.Layered.Impl.ReduceBasis.MVFaceEntry

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Plane
open Algorithm Structured Kit C5 ArrayKernel
open ArrayAudit (Words facts)

private def indexed (s : Words) (p start : ℕ) (xs : List ℤ) :=
  (xs.zipIdx start).foldl (fun h x => h.insert (p+x.2) x.1) s

private theorem indexed_outside (s : Words) (p start k : ℕ) (xs : List ℤ)
    (out : k<p+start ∨ p+start+xs.length≤k) : (indexed s p start xs)[k]?=s[k]? := by
  induction xs generalizing s start with
  | nil => rfl
  | cons x xs ih =>
    change (indexed (s.insert (p+start) x) p (start+1) xs)[k]?=_
    rw [ih _ _ (by simp only [List.length_cons] at out; omega)]
    have ne : p+start≠k := by simp only [List.length_cons] at out; omega
    simp [Std.TreeMap.getElem?_insert,show compare (p+start) k≠.eq by simpa using ne]

private theorem indexed_inside (s : Words) (p start : ℕ) (xs : List ℤ) (i : Fin xs.length) :
    (indexed s p start xs)[p+start+i.val]?=some xs[i] := by
  induction xs generalizing s start with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    change (indexed (s.insert (p+start) x) p (start+1) xs)[p+start+i.val]?=_
    cases i using Fin.cases with
    | zero =>
      rw [indexed_outside _ _ _ _ _ (Or.inl (by simp))]
      simp
    | succ j =>
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (s.insert (p+start) x) (start+1) j

theorem put_before (s : Words) (p : ℕ) (xs : List ℤ) {k : ℕ} (h : k<p) : (putAt s p xs)[k]?=s[k]? :=
  indexed_outside s p 0 k xs (Or.inl (by simpa))
theorem put_after (s : Words) (p : ℕ) (xs : List ℤ) {k : ℕ} (h : p+xs.length≤k) : (putAt s p xs)[k]?=s[k]? :=
  indexed_outside s p 0 k xs (Or.inr (by simpa))
theorem put_inside (s : Words) (p : ℕ) (xs : List ℤ) {k : ℕ} (h : k<xs.length) :
    (putAt s p xs)[p+k]?=some xs[k] := by simpa [indexed,putAt] using indexed_inside s p 0 xs ⟨k,h⟩

theorem flattenLength {α β} (f : α → List β) (xs : List α) (n : ℕ) (sz : ∀ x ∈ xs,(f x).length=n) :
    (xs.flatMap f).length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,sz a (by simp),ih (fun x hx => sz x (by simp [hx]))]
    simp [Nat.succ_mul,add_comm]
theorem flatWord {α β} (f : α → List β) (xs : List α) (n : ℕ) (sz : ∀ x∈xs,(f x).length=n)
    (i : Fin xs.length) (j : ℕ) (hj : j<n) : (xs.flatMap f)[i.val*n+j]?=(f xs[i])[j]? := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    have size := sz x (by simp)
    cases i using Fin.cases with
    | zero => simp [List.flatMap_cons,List.getElem?_append_left (by omega : j<(f x).length)]
    | succ i =>
      rw [List.flatMap_cons,List.getElem?_append_right (by simp [size,Nat.succ_mul]; omega)]
      simpa [size,Nat.succ_mul,add_comm,add_left_comm,add_assoc] using
        ih (fun a ha => sz a (by simp [ha])) i

theorem point_length {m} (t : Point m) : (pointData t).length=m*2 := by
  simpa [pointData] using flattenLength (fun i => qs (t i)) (List.finRange m) 2 (by intros; rfl)
theorem basis_length {m d} (B : Mat m d) : (basisData B).length=m*(d*2) := by
  simpa [basisData,pointData] using flattenLength (fun i => pointData (B i)) (List.finRange m) (d*2) (by
    intro i _; exact point_length _)

theorem point_word {m} (t : Point m) (i : Fin m) (b : Fin 2) :
    (pointData t)[i.val*2+b.val]?=(qs (t i))[b.val]? := by
  have h := flatWord (fun j => qs (t j)) (List.finRange m) 2 (by intros; rfl)
    ⟨i.val,by simpa using i.isLt⟩ b.val b.isLt
  simpa [pointData] using h

theorem basis_word {m d} (B : Mat m d) (i : Fin m) (j : Fin d) (b : Fin 2) :
    (basisData B)[i.val*(d*2)+(j.val*2+b.val)]?=(qs (B i j))[b.val]? := by
  have h := flatWord (fun i => pointData (B i)) (List.finRange m) (d*2) (by intro _ _; exact point_length _)
    ⟨i.val,by simpa using i.isLt⟩ (j.val*2+b.val) (by have := b.isLt; omega)
  simpa [basisData,pointData] using h.trans (by simpa using point_word (B i) j b)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Plane
