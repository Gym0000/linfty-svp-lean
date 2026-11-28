import LinftySVP.Layered.Impl.Terminal.OriginalOrder

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.ModelGroups
open Algorithm Structured Model Kit Termination Search.Terminal Moments

abbrev L (x : ScanPacket) := OccurrenceList.ofList x.left
abbrev R (x : ScanPacket) := OccurrenceList.ofList x.right
abbrev Id (x : ScanPacket) := TaggedID (L x) (R x)
abbrev Gr (x : ScanPacket) := Search.Terminal.Group (Id x)
def labelOf (x : ScanPacket) := Model.label x.a.B x.grid.gamma x.center
def groupsOf (x : ScanPacket) := labelGroups (L x) (R x) (labelOf x)
def record (x : ScanPacket) := compactRecord (L x) (R x) (labelOf x)
def items (x : ScanPacket) (g : Gr x) := g.members.map (record x)
def flatten (x : ScanPacket) (gs : List (Gr x)) := gs.flatMap (items x)

theorem actual_groups (x : ScanPacket) (j : Fin x.a.n) (pivot : Model.pivot x.grid.gamma.u=some j) (small : x.grid.gamma.u j < x.grid.gamma.p) :
    Radix.rounds x.grid.gamma.p.size (Occurrences.expected x)=flatten x (groupsOf x) := by
  let ids := taggedIds (L x) (R x)
  let lk := (labelOf x) ∘ taggedValue (L x) (R x)
  letI : NeZero x.grid.gamma.p := ⟨by omega⟩
  have bound (i : Id x) (_ : i ∈ ids) : lk i < 2^x.grid.gamma.p.size := by
    change Model.label x.a.B x.grid.gamma x.center _ < _; rw [Model.label,pivot]
    exact (ZMod.val_lt _).trans (Nat.lt_size_self _)
  rw [Occurrences.original_order]
  change Radix.rounds x.grid.gamma.p.size (ids.map (record x))=_
  rw [OriginalDirectoryOrder.mapped_rounds x.grid.gamma.p.size ids lk (record x) (fun _ => rfl) bound]
  have exp : (groupsOf x).flatMap Group.members=ids.mergeSort (fun i j => decide (lk i ≤ lk j)) := runs_flatMap .. 
  rw [← exp,List.map_flatMap]; rfl

theorem homogeneous (x : ScanPacket) {g : Gr x} (hg : g ∈ groupsOf x) (t : Radix.Record) (mem : t ∈ items x g) : t.key=(g.label : ℤ) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have h := groups_homogeneous ((labelOf x) ∘ taggedValue (L x) (R x)) (taggedIds (L x) (R x)) g hg i hi
  exact congrArg Nat.cast h

theorem not_empty (x : ScanPacket) {g : Gr x} (h : g ∈ groupsOf x) : (items x g).length > 0 := by
  rw [items,List.length_map]
  exact List.length_pos_iff.mpr (runs_nonempty _ _ g h)

theorem group_order (x : ScanPacket) : (groupsOf x).Pairwise (fun g h => g.label < h.label) := groups_labels_strict .. 

private theorem front_append (k : ℤ) (g suffix : List Radix.Record) (yes : ∀ x ∈ g, x.key=k) (no : ∀ x ∈ suffix, x.key≠k) :
    GroupCount.front k (g++suffix)=g := by
  induction g with
  | nil =>
    cases suffix with
    | nil => rfl
    | cons x xs => simp [GroupCount.front,no x List.mem_cons_self]
  | cons x xs ih =>
    simp only [List.cons_append,GroupCount.front,List.takeWhile_cons,yes x List.mem_cons_self,decide_true,if_true]
    exact congrArg (List.cons x) (ih (fun y hy => yes y (List.mem_cons_of_mem _ hy)))

theorem physical_front (x : ScanPacket) (g : Gr x) (gs : List (Gr x)) (suffix : (g::gs).Sublist (groupsOf x)) :
    GroupCount.front (g.label : ℤ) (flatten x (g::gs))=items x g := by
  apply front_append
  · exact homogeneous x (suffix.subset List.mem_cons_self)
  · intro t ht
    obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp ht
    have big := (List.pairwise_cons.mp ((group_order x).sublist suffix)).1 v hv
    have same := homogeneous x (suffix.subset (List.mem_cons_of_mem _ hv)) t mem
    omega

theorem ids (x : ScanPacket) {g : Gr x} (hg : g ∈ groupsOf x) :
    (items x g).map Radix.Record.id = (leftIds g).map (fun i => (i.val : ℤ)) ++
      (rightIds g).map (fun j => ((x.left.length+j.val : ℕ):ℤ)) := by
  change (g.members.map (record x)).map Radix.Record.id=_
  rw [List.map_map]
  change g.members.map (fun i => (combined (L x) (R x) i : ℤ))=_
  simpa only [List.map_map,List.map_append,Function.comp_def,L,OccurrenceList.ofList] using
    congrArg (List.map (fun i : ℕ => (i : ℤ))) (group_ids (L x) (R x) (labelOf x) g hg)

theorem count_left (x : ScanPacket) {g : Gr x} (hg : g ∈ groupsOf x) : GroupCount.leftCount x.left.length (items x g)=(leftIds g).length := by
  let pred := fun z : ℤ => decide (z < (x.left.length : ℤ))
  let ls : List (Fin x.left.length) := leftIds g
  let rs : List (Fin x.right.length) := rightIds g
  let left := ls.map fun i => (i.val : ℤ)
  let right := rs.map fun i => ((x.left.length+i.val : ℕ):ℤ)
  have left_ : left.filter pred=left := List.filter_eq_self.mpr (by
    intro v hv; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    change decide ((i.val : ℤ) < (x.left.length : ℤ))=true; exact decide_eq_true (by exact_mod_cast i.isLt))
  have right_ : right.filter pred=[] := List.filter_eq_nil_iff.mpr (by
    intro v hv; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    change ¬decide (((x.left.length+i.val : ℕ):ℤ) < (x.left.length : ℤ))=true; simp)
  have mapped : (((items x g).map Radix.Record.id).filter pred).length = GroupCount.leftCount x.left.length (items x g) := by
    rw [List.filter_map,List.length_map]; rfl
  rw [← mapped]
  have parts : (items x g).map Radix.Record.id=left++right := ids x hg
  rw [parts,List.filter_append,left_,right_,List.append_nil]
  exact List.length_map ..

end LinftySVP.Layered.Main.Impl.Terminal.Directory.ModelGroups
