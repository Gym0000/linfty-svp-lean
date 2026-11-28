import LinftySVP.Layered.Enumeration.Impl.Radix.Journal
import Mathlib.Data.List.Sort

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input)
open Search.Terminal.Radix (Record rounds rounds_sorted rounds_perm rounds_length)
open scoped Classical

def liveVector {a : Input} (j : Journal a.n) (i : Fin (liveCount j)) : Vec a.n :=
  j.rows[j.first+i.val]'(by have hi := i.isLt; change i.val < j.rows.length-j.first at hi; omega)

def indexRecordAt (p : Prices) (a : Input) (j : Journal a.n) (i : Fin (liveCount j)) : Record :=
  ⟨p.recordKey a (coord a.B (liveVector j i)), i.val, 0⟩

def records (p : Prices) (a : Input) (j : Journal a.n) : List Record :=
  List.ofFn (indexRecordAt p a j)

@[simp] theorem records_length (p : Prices) (a : Input) (j : Journal a.n) :
    (records p a j).length = liveCount j := List.length_ofFn

theorem liveVector_mem {a : Input} (j : Journal a.n) (i : Fin (liveCount j)) :
    liveVector j i ∈ j.rows := List.getElem_mem ..

theorem liveVector_active {a : Input} (j : Journal a.n) (i : Fin (liveCount j)) :
    liveVector j i ∈ j.active := by
  simp only [Journal.active, List.mem_toFinset]
  exact List.mem_iff_getElem.mpr ⟨i.val,by simp,List.getElem_drop⟩

def vectorOf {a : Input} (j : Journal a.n) (x : Record) : Vec a.n :=
  j.rows[j.first+x.id.toNat]?.getD 0

@[simp] theorem vectorOf_at (p : Prices) (a : Input) (j : Journal a.n) (i : Fin (liveCount j)) :
    vectorOf j (indexRecordAt p a j i) = liveVector j i := by
  have hi : j.first+i.val < j.rows.length := by have hi := i.isLt; change i.val < j.rows.length-j.first at hi; omega
  simp [vectorOf,indexRecordAt,liveVector,hi]

theorem record_spec {p : Prices} {a : Input} {j : Journal a.n} {x : Record}
    (h : x ∈ records p a j) :
    0 ≤ x.id ∧ x.id.toNat < liveCount j ∧
    x.key = (p.recordKey a (coord a.B (vectorOf j x)) : ℤ) ∧ vectorOf j x ∈ j.rows := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  rw [vectorOf_at]; exact ⟨Int.natCast_nonneg _,i.isLt,rfl,liveVector_mem j i⟩

theorem record_key_bounds {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (lg : LogData p a j m) {x : Record} (hx : x ∈ records p a j) :
    0 ≤ x.key ∧ x.key < (2 : ℤ) ^ p.keyWidth a := by
  obtain ⟨_,_,key,mem⟩ := record_spec hx
  rw [key]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast recordKey_lt_two_pow p a (coord a.B (vectorOf j x)) (lg.good _ mem).2.2.2⟩

theorem record_words {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (lg : LogData p a j m) {x : Record} (hx : x ∈ records p a j) :
    bits x.key ≤ ((p.window a).env 0).width ∧ bits x.id ≤ ((p.window a).env 0).width := by
  obtain ⟨pos,id,key,mem⟩ := record_spec hx
  refine ⟨key ▸ width_pow_bound p a (recordKey_lt_two_pow p a _ (lg.good _ mem).2.2.2).le, ?_⟩
  rw [← Int.toNat_of_nonneg pos]; exact slots_width p a (id.le.trans lg.live_bounds.2)

def dedupAfter (prev : ℤ) : List Record → List Record
  | [] => []
  | x :: xs =>
    if prev < x.key then x :: dedupAfter x.key xs else dedupAfter x.key xs

theorem dedup_sublist (prev : ℤ) (xs : List Record) : List.Sublist (dedupAfter prev xs) xs := by
  induction xs generalizing prev with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    simp only [dedupAfter]; split
    · exact (ih x.key).cons_cons x
    · exact (ih x.key).cons x

private theorem dedup_above {xs : List Record} {prev : ℤ}
    (sorted : xs.Pairwise (fun x y => x.key ≤ y.key))
    (lb : ∀ x ∈ xs, prev ≤ x.key) :
    (dedupAfter prev xs).Pairwise (fun x y => x.key < y.key) ∧
    (∀ x ∈ dedupAfter prev xs, prev < x.key) ∧
    (∀ x ∈ xs, prev < x.key → ∃ y ∈ dedupAfter prev xs, y.key = x.key) := by
  induction xs generalizing prev with
  | nil => simp [dedupAfter]
  | cons x xs ih =>
    obtain ⟨low,order⟩ := List.pairwise_cons.mp sorted
    obtain ⟨strict,above,cover⟩ := ih order low
    by_cases yes : prev < x.key
    · simp only [dedupAfter,ite_eq_left yes,List.pairwise_cons, List.mem_cons]
      refine ⟨⟨above,strict⟩, by rintro y (rfl | hy); exact yes; exact yes.trans (above _ hy), ?_⟩
      rintro y (eq | hy) _
      · subst y; exact ⟨x,Or.inl rfl,rfl⟩
      · rcases (low y hy).lt_or_eq with lt | eq
        · obtain ⟨z,hz,he⟩ := cover y hy lt; exact ⟨z,Or.inr hz,he⟩
        · exact ⟨x,Or.inl rfl,eq⟩
    · have eq : prev = x.key := le_antisymm (lb _ (by simp)) (le_of_not_gt yes)
      simp only [dedupAfter,ite_eq_right yes]
      refine ⟨strict,by simpa only [eq] using above, ?_⟩
      rintro y hy hlt; rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact cover y hy (by omega)

theorem ordered_eq_of_strictMono (a : Input) (S : Finset (Vec a.n)) (vs : List (Vec a.n))
    (hlattice : ∀ v ∈ vs, v ∈ lattice a.B) (hmem : ∀ v, v ∈ vs ↔ v ∈ S)
    (hsorted : vs.Pairwise (fun u v => toLex (coord a.B u) < toLex (coord a.B v))) :
    vs = ordered a S := by
  let f : Vec a.n → Lex (Fin a.n → ℤ) := fun v => toLex (coord a.B v)
  let g : Lex (Fin a.n → ℤ) → Vec a.n := fun k => latticeMap a.B (ofLex k)
  have hmap_vs : (vs.map f).map g = vs := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id vs]
    exact List.map_congr_left (fun v hv => latticeMap_coord_pub a.valid.2 (hlattice v hv))
  let keys := S.image f
  have hsort_strict : (keys.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((keys.pairwise_sort (· ≤ ·)).and (keys.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hkeys_eq : vs.map f = keys.sort (· ≤ ·) :=
    List.Pairwise.eq_of_mem_iff (List.pairwise_map.mpr hsorted) hsort_strict fun k => by
      rw [Finset.mem_sort, Finset.mem_image, List.mem_map]
      exact ⟨fun ⟨v,hv,hk⟩ => ⟨v,(hmem v).mp hv,hk⟩,fun ⟨v,hv,hk⟩ => ⟨v,(hmem v).mpr hv,hk⟩⟩
  exact hmap_vs.symm.trans (congrArg (List.map g) hkeys_eq)

theorem sorted_dedup_ordered {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (lg : LogData p a j m) :
    (dedupAfter (-1) (rounds (p.keyWidth a) (records p a j))).map (vectorOf j) =
      ordered a j.active := by
  let xs := rounds (p.keyWidth a) (records p a j)
  have perm : xs.Perm (records p a j) := rounds_perm ..
  have lb (x : Record) (h : x ∈ xs) : -1 < x.key :=
    (by decide : (-1 : ℤ) < 0).trans_le (record_key_bounds lg (perm.mem_iff.mp h)).1
  obtain ⟨order,_,cover⟩ := dedup_above (rounds_sorted _ _ fun _ h => record_key_bounds lg h) (fun x h => (lb x h).le)
  have memRec (x : Record) (h : x ∈ dedupAfter (-1) xs) : x ∈ records p a j := perm.mem_iff.mp ((dedup_sublist _ _).subset h)
  have good (x : Record) (h : x ∈ records p a j) := lg.good _ (record_spec h).2.2.2
  have key (x : Record) (h : x ∈ records p a j) := (record_spec h).2.2.1
  refine ordered_eq_of_strictMono a j.active _ (fun v hv => ?_) (fun v => ⟨fun hv => ?_, fun hv => ?_⟩) ?_
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv; exact (good _ (memRec x hx)).1
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (memRec x hx)
    rw [← hi,vectorOf_at]; exact liveVector_active j i
  · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    let ix : Fin (liveCount j) := ⟨i,by simpa using hi⟩
    let x := indexRecordAt p a j ix
    have hx : x ∈ records p a j := List.mem_ofFn.mpr ⟨ix,rfl⟩
    obtain ⟨y,hy,eq⟩ := cover x (perm.mem_iff.mpr hx) (lb x (perm.mem_iff.mpr hx))
    have yr := memRec y hy
    have eqk : p.recordKey a (coord a.B (vectorOf j y)) = p.recordKey a (coord a.B (vectorOf j x)) := by
      exact_mod_cast (key y yr).symm.trans (eq.trans (key x hx))
    have eqv := congrArg (latticeMap a.B) ((recordKey_eq_iff p a _ _ (good _ yr).2.2.2 (good _ hx).2.2.2).mp eqk)
    rw [latticeMap_coord_pub a.valid.2 (good _ yr).1, latticeMap_coord_pub a.valid.2 (good _ hx).1, vectorOf_at] at eqv
    exact List.mem_map.mpr ⟨y,hy,eqv.trans List.getElem_drop.symm⟩
  · exact List.pairwise_map.mpr <| order.imp_of_mem fun {x y} hx hy lt =>
      (recordKey_lt_iff_lex p a _ _ (good _ (memRec x hx)).2.2.2 (good _ (memRec y hy)).2.2.2).mp (by
        rw [key x (memRec x hx),key y (memRec y hy)] at lt; exact_mod_cast lt)

end LinftySVP.Layered.Enumeration.Impl.Radix
