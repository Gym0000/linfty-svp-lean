import LinftySVP.Layered.Impl.Terminal.Label

/-! The sorted record stream in C10 is exactly the concatenation of the
frozen groups, with side and original occurrence ID attached to each key. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Model Moments Search.Terminal

theorem group_members {α : Type} (L R : OccurrenceList α) (key : α → ℕ)
    (g : Search.Terminal.Group (TaggedID L R)) (hg : g ∈ labelGroups L R key) :
    g.members = (taggedIds L R).filter (fun i => decide (key (taggedValue L R i) = g.label)) := by
  let val := fun t : TaggedID L R => key (taggedValue L R t)
  let members := fun t : Search.Terminal.Group (TaggedID L R) => t.members
  let gs := labelGroups L R key
  have unique (t : Search.Terminal.Group (TaggedID L R)) (ht : t ∈ gs) :
      (t.members.filter fun i => decide (val i = g.label)) = if t = g then g.members else [] := by
    have same := groups_homogeneous val (taggedIds L R) t ht
    by_cases eq : t=g
    · subst t
      exact (List.filter_eq_self.mpr fun i hi => decide_eq_true (same i hi)).trans (ite_eq_left rfl).symm
    · rw [ite_eq_right eq]
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      have labels : t.label ≠ g.label := fun e => eq (groups_same_label val (taggedIds L R) ht hg e)
      simp [same i hi,labels]
  have a := OriginalDirectoryOrder.mergeSort_filter (fun i => (val i : ℤ)) (taggedIds L R) g.label
  simp only [Int.ofNat_le, Int.natCast_inj] at a
  have cat : gs.flatMap members = (taggedIds L R).mergeSort (fun x y => val x ≤ val y) :=
    runs_flatMap ..
  rw [← cat] at a
  have nd : gs.Nodup := (groups_labels_nodup val (taggedIds L R)).of_map
  rw [← a]
  have hmem : g ∈ gs := hg
  have hfilter : List.filter (fun i => decide (val i = g.label)) (gs.flatMap members) =
      gs.flatMap (fun t => if t = g then g.members else []) := by
    rw [List.filter_flatMap]
    apply List.flatMap_congr
    exact unique
  rw [hfilter]
  clear hfilter cat a unique
  generalize gs = ts at hmem nd ⊢
  induction ts with
  | nil => simp at hmem
  | cons t ts ih =>
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.mp hmem with rfl | hi
    · have tail : ts.flatMap (fun t => if t = g then g.members else []) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro y hy
        have ne : y ≠ g := fun h => nd.1 (h ▸ hy)
        simp [ne]
      simp [List.flatMap_cons,tail]
    · have ne : t ≠ g := fun e => nd.1 (e ▸ hi)
      simpa [List.flatMap_cons,ne] using ih hi nd.2

end LinftySVP.Layered.Main.Impl.Terminal.Directory
