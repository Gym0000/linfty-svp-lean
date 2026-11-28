import LinftySVP.Layered.Impl.Merge.Layers
import LinftySVP.Layered.Impl.Merge.KeyRows

/-! Positions in the stable counting sort used by buildBuckets. During the
reverse pass the cursor of each bucket equals its start plus its outstanding
prefix count. Zero-size buckets may share a start. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.BucketPlan
open Search PrefixRuntimeScheduler Model

variable {C M : ℕ}
abbrev Keys (C M : ℕ) := Fin M → Fin C

def before (key : Keys C M) (b : ℕ) := ((List.ofFn key).filter fun k => k.val < b).length

def ids (key : Keys C M) (b : Fin C) := (List.finRange M).filter fun i => key i = b

theorem before_zero (key : Keys C M) : before key 0 = 0 := by simp [before]

theorem before_bound (key : Keys C M) (b : ℕ) : before key b ≤ M :=
  (List.length_filter_le ..).trans_eq List.length_ofFn

theorem before_mono (key : Keys C M) {b c : ℕ} (le : b ≤ c) : before key b ≤ before key c := by
  unfold before
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro x _ hx
  exact decide_eq_true (of_decide_eq_true hx |>.trans_le le)

theorem before_succ (key : Keys C M) (b : Fin C) :
    before key (b.val+1) = before key b.val + RuntimeBuild.countAt key M b := by
  rw [RuntimeBuild.countAt_final]
  unfold before
  induction List.ofFn key with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> simp_all only [List.length_cons] <;> omega

theorem count_mono (key : Keys C M) (b : Fin C) {j k : ℕ} (le : j ≤ k) :
    RuntimeBuild.countAt key j b ≤ RuntimeBuild.countAt key k b := by
  induction le with
  | refl => rfl
  | step _ ih => exact ih.trans (by rw [RuntimeBuild.countAt]; omega)

def position (key : Keys C M) (i : Fin M) :=
  before key (key i).val + RuntimeBuild.countAt key i.val (key i)

theorem position_inside (key : Keys C M) (i : Fin M) :
    before key (key i).val ≤ position key i ∧ position key i < before key ((key i).val+1) := by
  have bound := count_mono key (key i) i.isLt
  rw [RuntimeBuild.countAt_succ,if_pos rfl] at bound
  unfold position
  rw [before_succ]
  omega

theorem position_lt (key : Keys C M) (i : Fin M) : position key i < M :=
  (position_inside key i).2.trans_le (before_bound ..)

theorem position_injective (key : Keys C M) : Function.Injective (position key) := by
  intro i j eq
  have hi := position_inside key i
  have hj := position_inside key j
  have same : key i = key j := by
    by_contra h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with lt|gt
    · exact (hi.2.trans_le (before_mono key lt)).not_ge (eq ▸ hj.1)
    · exact (hj.2.trans_le (before_mono key gt)).not_ge (eq ▸ hi.1)
  have increasing {a b : Fin M} (lt : a.val < b.val) (cat : key a = key b) :
      position key a < position key b := by
    have next := count_mono key (key a) lt
    rw [RuntimeBuild.countAt_succ,if_pos rfl] at next
    unfold position
    rw [← cat]
    omega
  by_contra h
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with lt|gt
  · have := increasing lt same; omega
  · have := increasing gt same.symm; omega

theorem hist_length (key : Keys C M) (b : Fin C) : (ids key b).length = RuntimeBuild.countAt key M b := by
  rw [RuntimeBuild.countAt_final,List.ofFn_eq_map,List.filter_map, List.length_map]
  rfl

theorem rank_of_id (key : Keys C M) (b : Fin C) (i : Fin (ids key b).length) :
    let j := (ids key b)[i.val]
    key j = b ∧ RuntimeBuild.countAt key j.val b = i.val := by
  let vals := List.finRange M
  let keep (i : Fin M) : Bool := decide (key i = b)
  let bucket := vals.filter keep
  let j : Fin M := bucket[i.val]'i.isLt
  have kept : key j = b := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
  have count : RuntimeBuild.countAt key j.val b = ((vals.take j.val).filter keep).length := by
    rw [RuntimeBuild.countAt_eq_count_take _ _ j.isLt.le,List.ofFn_eq_map,← List.map_take,
      List.count_eq_length_filter,List.filter_map,List.length_map]
    congr 2
  refine ⟨kept,count.trans ?_⟩
  have hj : vals[j.val]'(by simp [vals]) = j := by simp [vals]
  let pre := (vals.take j.val).filter keep
  let post := (vals.drop (j.val+1)).filter keep
  have split : bucket = pre ++ j :: post := by
    have separate := List.take_append_drop j.val vals
    rw [List.drop_eq_getElem_cons (by simp [vals] : j.val < vals.length),hj] at separate
    change vals.filter keep = _
    conv_lhs => rw [← separate]
    simp [pre,post,keep,kept]
  have uniq : bucket.Nodup := (List.nodup_finRange M).filter keep
  have atStart : pre.length < bucket.length := by rw [split]; simp
  have named : bucket[pre.length] = j := by simp [split]
  have index := uniq.getElem_inj_iff (i := pre.length) (j := i.val) (hi := atStart) (hj := i.isLt)
  exact index.mp (named.trans (show bucket[i.val]'i.isLt = j from rfl).symm)

def keys {n} (r : Key.Radius) (Y : Moments.OccurrenceList (Vec n)) : Keys (3^n) Y.length :=
  fun i => (Key.OfRow false r (Y.value i)).code

theorem ids_eq_lookup {n} (r : Key.Radius) (Y : Moments.OccurrenceList (Vec n)) (b : ClassVector 3 n) :
    FiniteTable.lookup (histogram (InternalWork.occurrenceRecords Y (ternary r.value))) b =
      ids (keys r Y) b.code := by
  rw [histogram_lookup]
  simp only [InternalWork.occurrenceRecords,List.ofFn_eq_map,List.filter_map,List.map_map,Function.comp_def]
  unfold ids
  simp [keys,Key.right_key,(ClassVector.code_injective 3 n).eq_iff]

theorem histogram_count {n} (r : Key.Radius) (Y : Moments.OccurrenceList (Vec n)) (b : Fin (3^n)) :
    tableValues (FiniteTable.map List.length (histogram (InternalWork.occurrenceRecords Y (ternary r.value)))) b.val =
      RuntimeBuild.countAt (keys r Y) Y.length b := by
  obtain ⟨u,rfl⟩ := ClassVector.code_surjective 3 n b
  rw [tableValues_code,FiniteTable.lookup_map,ids_eq_lookup,hist_length]

theorem buckets_of_positions {n} (r : Key.Radius) (Y : Moments.OccurrenceList (Vec n))
    (starts pool rows stride : ℕ) (m : Algorithm.Memory)
    (offsets : ∀ b : Fin (3^n), m (starts+b.val) = (before (keys r Y) b.val : ℕ))
    (placed : ∀ i, m (pool+position (keys r Y) i) = (i.val : ℕ)) :
    Layers.Buckets ⟨3^n,starts,pool,rows,stride,Y.length⟩ m
      (histogram (InternalWork.occurrenceRecords Y (ternary r.value))) 0 := by
  intro b
  let key := keys r Y
  let start := before key b.code.val
  let valid (l : List Y.ID) := ∀ i : Fin l.length, m (pool+(start+i.val)) = (l[i.val].val : ℤ)
  have good : valid (ids key b.code) := by
    intro i
    obtain ⟨cat,rank⟩ := rank_of_id key b.code i
    have result := placed ((ids key b.code)[i.val])
    change m (pool+position key _) = _ at result
    simpa only [position,cat,rank] using result
  have eqn := ids_eq_lookup r Y b
  refine ⟨start,by simpa using offsets b.code,?_,(congrArg valid eqn).mpr good⟩
  dsimp only
  rw [eqn,hist_length]
  change before key b.code.val + RuntimeBuild.countAt key Y.length b.code ≤ Y.length
  rw [← before_succ]
  exact before_bound .. 

end LinftySVP.Layered.Main.Impl.Merge.BucketPlan
