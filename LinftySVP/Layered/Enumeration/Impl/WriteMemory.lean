import LinftySVP.Layered.Enumeration.Specification
import LinftySVP.Layered.Impl.Write

/-! Physical layout for the enumeration writer. Input rows are contiguous
canonical numerator/denominator pairs. During encoding only destinations
246–256 are redirected, to avoid aliasing live registers and the control cell. -/

namespace LinftySVP.Layered.Enumeration.Write

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit FasterSVP.GDD26

abbrev coordinates {n : ℕ} (vs : List (Vec n)) : List ℚ :=
  vs.flatMap List.ofFn

abbrev coordinateWords (qs : List ℚ) : List ℤ :=
  qs.flatMap Model.wordsQ

abbrev coordinateBits (qs : List ℚ) : List Bool :=
  qs.flatMap encRat

def Reads (m : Memory) (p : ℕ) (xs : List ℤ) : Prop :=
  ∀ i (hi : i < xs.length), m (p+i) = xs[i]

/-- Two headers at p and p+1, then one contiguous row per vector. Each
coordinate has the same canonical numerator and denominator words as C15. -/
structure VectorArena (p n : ℕ) (vs : List (Vec n)) (m : Memory) : Prop where
  dimension : m p = n
  count : m (p+1) = vs.length
  data : Reads m (p+2) (coordinateWords (coordinates vs))

@[simp] theorem coordinates_length {n : ℕ} (vs : List (Vec n)) :
    (coordinates vs).length = vs.length*n := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp [ih,Nat.add_mul,Nat.add_comm]

@[simp] theorem coordinateWords_length (qs : List ℚ) :
    (coordinateWords qs).length = 2*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [Model.wordsQ,ih,Nat.mul_add,Nat.add_assoc]

theorem encodeVectorList_eq {n : ℕ} (vs : List (Vec n)) :
    encodeVectorList vs = encNat n ++ encNat vs.length ++ coordinateBits (coordinates vs) := by
  unfold encodeVectorList
  congr 1
  have payload (xs : List (Vec n)) : (xs.map encVec).flatten = coordinateBits (coordinates xs) := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      simp only [List.map_cons,List.flatten_cons,List.flatMap_cons,List.flatMap_append,← ih]
      simp [encVec,List.flatMap_def,List.map_ofFn,Function.comp_def]
  exact payload vs

/-- The exclusive write domain. The shadow interval starts with a slot for
the length header, followed by the slots for addresses 246 through 256. -/
def writeCells (p len : ℕ) : Finset ℕ :=
  Finset.range (len+1) ∪ (Finset.Ico 246 257 ∪ Finset.Ico (p-12) p)

def stagedAddr (p j : ℕ) : ℕ :=
  if j ≤ 245 then j else if j ≤ 256 then p-12+(j-245) else j

structure Placement (w : Window) (p len : ℕ) : Prop where
  room : max (len+1) 257 + 12 ≤ p
  top : p ≤ w.hi

theorem Placement.ctl_lt {w : Window} {p len : ℕ} (h : Placement w p len) :
    ctl < w.hi := by
  have hr := h.room
  have ht := h.top
  have hm := le_max_right (len+1) 257
  change 256 < w.hi
  omega

theorem addrWidth (w : Window) {a : ℕ} (ha : a ≤ w.hi) :
    bits (a : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le ha).trans (by simp [Window.env]; omega)

theorem Placement.small {w : Window} {p len : ℕ} (h : Placement w p len) {a : ℕ}
    (ha : a ≤ 256) : bits (a : ℤ) ≤ (w.env 0).width :=
  addrWidth w (ha.trans (by have := h.ctl_lt; change 256 < w.hi at this; omega))

theorem Placement.end_le {w : Window} {p len : ℕ} (h : Placement w p len) :
    len+1 ≤ p-12 := by
  have := h.room
  have := le_max_left (len+1) 257
  omega

theorem Placement.shadow_ge {w : Window} {p len : ℕ} (h : Placement w p len) :
    257 ≤ p-12 := by
  have := h.room
  have := le_max_right (len+1) 257
  omega

theorem Placement.staged_lt {w : Window} {p len j : ℕ} (h : Placement w p len)
    (hj : j ≤ len) : stagedAddr p j < p := by
  have := h.end_le
  have := h.shadow_ge
  unfold stagedAddr
  split <;> (try split) <;> omega

theorem Placement.staged_not_bank {w : Window} {p len j : ℕ} (h : Placement w p len) :
    stagedAddr p j ∉ Finset.Ico 246 257 := by
  have := h.shadow_ge
  simp only [Finset.mem_Ico,stagedAddr]
  split <;> (try split) <;> omega

theorem Placement.staged_inj {w : Window} {p len i j : ℕ} (h : Placement w p len)
    (hi : i ≤ len) (hj : j ≤ len) (e : stagedAddr p i = stagedAddr p j) :
    i = j := by
  have := h.end_le
  unfold stagedAddr at e
  split at e <;> (try split at e) <;> (try split at e) <;> (try split at e) <;> omega

theorem Placement.staged_mem {w : Window} {p len j : ℕ} (h : Placement w p len)
    (hj : j ≤ len) : stagedAddr p j ∈ writeCells p len := by
  have := h.shadow_ge
  simp only [writeCells,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,stagedAddr]
  split <;> (try split) <;> omega

theorem Placement.write_lt {w : Window} {p len a : ℕ} (h : Placement w p len)
    (ha : a ∈ writeCells p len) : a < p := by
  have := h.end_le
  have := h.shadow_ge
  simp only [writeCells,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at ha
  omega

theorem VectorArena.keep {w : Window} {p n len : ℕ} {vs : List (Vec n)} {m u : Memory}
    (h : VectorArena p n vs m) (place : Placement w p len)
    (same : SameOutside (writeCells p len) m u) : VectorArena p n vs u := by
  have keep (a : ℕ) (ha : p ≤ a) : u a = m a :=
    same a (fun hw => (Nat.not_lt_of_ge ha) (place.write_lt hw))
  exact ⟨(keep _ le_rfl).trans h.dimension,
    (keep _ (by omega)).trans h.count,
    fun i hi => (keep _ (by omega)).trans (h.data i hi)⟩

abbrev tag := Main.Impl.Write.digit

/-- The next tagged bit goes at logical address i. The shadow base is p-12. -/
structure StreamAt (p i : ℕ) (m : Memory) : Prop where
  cursor : m 248 = i
  shadow : m 249 = (p-12 : ℕ)
  one : m 254 = 1
  two : m 255 = 2

theorem StreamAt.keep {p i : ℕ} {m u : Memory} {D : Finset ℕ}
    (h : StreamAt p i m) (f : SameOutside D m u)
    (hc : 248 ∉ D) (hs : 249 ∉ D) (ho : 254 ∉ D) (ht : 255 ∉ D) : StreamAt p i u :=
  ⟨(f _ hc).trans h.cursor,(f _ hs).trans h.shadow,(f _ ho).trans h.one,(f _ ht).trans h.two⟩

theorem StreamAt.transfer {p i : ℕ} {m : Memory} (h : StreamAt p i m) :
    StreamAt p i (m.update ctl 1) := by
  exact h.keep ((SameOutside.refl {ctl} m).update (by decide) 1)
    (by decide) (by decide) (by decide) (by decide)

def streamSlots (p i k : ℕ) : Finset ℕ :=
  (Finset.Ico i (i+k)).image (stagedAddr p)

/-- A segment has materialized every tag and lists which physical slots it
can overwrite. Composing adjacent segments keeps earlier emitted tags. -/
structure Segment (D : Finset ℕ) (p i : ℕ) (bs : List Bool) (m u : Memory) : Prop where
  frame : SameOutside (D ∪ streamSlots p i bs.length) m u
  tagged : ∀ j (hj : j < bs.length), u (stagedAddr p (i+j)) = (tag bs[j] : ℕ)

theorem segment_keep_bank {w : Window} {p len i k a : ℕ} {D : Finset ℕ} {m u : Memory}
    (place : Placement w p len) (f : SameOutside (D ∪ streamSlots p i k) m u)
    (ha : a ∈ Finset.Ico 246 257) (hn : a ∉ D) : u a = m a := by
  apply f
  simp only [Finset.mem_union,streamSlots,Finset.mem_image,not_or,not_exists,not_and]
  exact ⟨hn,fun j _ eq => place.staged_not_bank (eq.symm ▸ ha)⟩

theorem segment_keep_arena {w : Window} {p len i k a : ℕ} {D : Finset ℕ} {m u : Memory}
    (place : Placement w p len) (ri : i+k ≤ len+1)
    (f : SameOutside (D ∪ streamSlots p i k) m u) (ha : p ≤ a) (hn : a ∉ D) :
    u a = m a := by
  apply f
  simp only [Finset.mem_union,streamSlots,Finset.mem_image,Finset.mem_Ico,not_or,not_exists,not_and]
  exact ⟨hn,fun j hj eq => (Nat.not_lt_of_ge ha) (eq ▸ place.staged_lt (by omega))⟩

namespace Segment

theorem empty (D : Finset ℕ) (p i : ℕ) {m u : Memory} (f : SameOutside D m u) :
    Segment D p i [] m u :=
  ⟨f.mono Finset.subset_union_left,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

theorem mono {D E : Finset ℕ} {p i : ℕ} {bs : List Bool} {m u : Memory}
    (h : Segment D p i bs m u) (inc : D ⊆ E) : Segment E p i bs m u :=
  ⟨h.frame.mono (Finset.union_subset_union inc (by rfl)),h.tagged⟩

theorem before {D : Finset ℕ} {p i : ℕ} {bs : List Bool} {m u v : Memory}
    (f : SameOutside D m u) (s : Segment D p i bs u v) : Segment D p i bs m v :=
  ⟨(f.mono Finset.subset_union_left).trans s.frame,s.tagged⟩

theorem after {w : Window} {D : Finset ℕ} {p len i : ℕ} {bs : List Bool} {m u v : Memory}
    (s : Segment D p i bs m u) (place : Placement w p len)
    (inc : D ⊆ Finset.Ico 246 257) (f : SameOutside D u v) : Segment D p i bs m v :=
  ⟨s.frame.trans (f.mono Finset.subset_union_left),
    fun j hj => (f _ (fun hd => place.staged_not_bank (inc hd))).trans (s.tagged j hj)⟩

theorem append {w : Window} {D : Finset ℕ} {p len i : ℕ} {bs cs : List Bool} {m u v : Memory}
    (place : Placement w p len) (room : i+bs.length+cs.length ≤ len+1)
    (inc : D ⊆ Finset.Ico 246 257)
    (s : Segment D p i bs m u) (t : Segment D p (i+bs.length) cs u v) :
    Segment D p i (bs++cs) m v := by
  have lsub (j : ℕ) (hj : j ∈ streamSlots p i bs.length) :
      j ∈ streamSlots p i (bs++cs).length := by
    simp only [streamSlots,Finset.mem_image,Finset.mem_Ico,List.length_append] at *
    obtain ⟨k,hk,rfl⟩ := hj
    exact ⟨k,by omega,rfl⟩
  have rsub (j : ℕ) (hj : j ∈ streamSlots p (i+bs.length) cs.length) :
      j ∈ streamSlots p i (bs++cs).length := by
    simp only [streamSlots,Finset.mem_image,Finset.mem_Ico,List.length_append] at *
    obtain ⟨k,hk,rfl⟩ := hj
    exact ⟨k,by omega,rfl⟩
  refine ⟨(s.frame.mono (Finset.union_subset_union (by rfl) lsub)).trans
    (t.frame.mono (Finset.union_subset_union (by rfl) rsub)),?_⟩
  intro j hj
  by_cases h : j < bs.length
  · rw [List.getElem_append_left h, t.frame]
    · exact s.tagged j h
    · simp only [Finset.mem_union,streamSlots,Finset.mem_image,Finset.mem_Ico,not_or,not_exists,not_and]
      refine ⟨fun hd => place.staged_not_bank (inc hd),fun k hk eq => ?_⟩
      have := place.staged_inj (by omega) (by omega) eq
      omega
  · have hc : j-bs.length < cs.length := by simp only [List.length_append] at hj; omega
    rw [List.getElem_append_right (by omega)]
    simpa only [show i+bs.length+(j-bs.length) = i+j by omega] using t.tagged (j-bs.length) hc

theorem global_frame {w : Window} {D : Finset ℕ} {p len i : ℕ} {bs : List Bool} {m u : Memory}
    (s : Segment D p i bs m u) (place : Placement w p len)
    (room : i+bs.length ≤ len+1) (inc : D ⊆ Finset.Ico 246 257) :
    SameOutside (writeCells p len) m u := by
  apply s.frame.mono
  intro a ha
  rcases Finset.mem_union.mp ha with hd|hs
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (inc hd))
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    have := Finset.mem_Ico.mp hj
    exact place.staged_mem (by omega)

end Segment

end LinftySVP.Layered.Enumeration.Write
