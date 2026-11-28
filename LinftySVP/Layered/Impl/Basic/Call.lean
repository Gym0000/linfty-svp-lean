import LinftySVP.Layered.Impl.Basic.Fuel
import LinftySVP.Layered.Impl.Leaf.Copy

/-! A wire call from a caller window `w` into a child window `c` above the
caller's spill page. The caller keeps its packet, a live prefix of the spill
page and the back link. The unused spill cells are framed with their actual
contents, so the logical index of a call never depends on scratch words. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)

/-- Exactly the cells of a packet window, with arbitrary contents. -/
def Dom (w : Window) : HProp := fun h => HasDomain h (footprint w)

/-- The window is owned next to the caller's frame. -/
def Owns (w : Window) (F : HProp) (m : Memory) : Prop := holds (Dom w ∗ F) m

private theorem slice_domain (d : Finset ℕ) (v : ℕ → ℤ) : HasDomain (Heap.slice d v) d := by
  intro i
  by_cases h : i ∈ d <;> simp [Heap.slice,h]

theorem Owns.ofPacket {w : Window} {xs : List ℤ} {F : HProp} {m : Memory}
    (h : holds (packet w xs ∗ F) m) : Owns w F m :=
  holds_mono (sep_mono (fun _ hp => packet_domain hp) (fun _ hf => hf)) h

theorem Owns.step {w : Window} {F : HProp} {m u : Memory} (h : Owns w F m)
    (same : SameOutside (footprint w) m u) : Owns w F u :=
  replaceSlice h (fun _ hd => hd) same (slice_domain _ _)

theorem Owns.fill {w : Window} {F Q : HProp} {m : Memory} (h : Owns w F m)
    (q : Q (Heap.slice (footprint w) m)) : holds (Q ∗ F) m :=
  replaceSlice h (fun _ hd => hd) (SameOutside.refl _ _) q

/-- Placement of the child window: `pg` cells of spill page, then the child. -/
structure Geometry (w c : Window) (ps : List ℤ) (pg : ℕ) : Prop where
  ptr : c.ptr = w.ptr+ps.length+1+pg
  top : c.hi = w.hi

/-- The caller's part of a call precondition, in the frozen shape of `parked`. -/
def Parked (w c : Window) (ps saved : List ℤ) : HProp :=
  IsArray w.ptr ((ps.length : ℤ) :: ps) ∗ IsArray (w.ptr+ps.length+1) saved ∗
    ((c.ptr-1) ↦ₕ (w.ptr : ℤ))

/-- Raw memory before a child call: the child packet is complete and the
caller's packet, live spill prefix and back link are in place. -/
structure Staged (w c : Window) (ps saved ys : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  childReg : m 7 = c.ptr
  zero : m 8 = 0
  packet : PacketData c ys (m.update 0 c.ptr)
  parent : Stored m w.ptr ((ps.length : ℤ) :: ps)
  saved : Stored m (w.ptr+ps.length+1) saved
  link : m (c.ptr-1) = w.ptr

/-- Raw memory after the return adapter. -/
structure Resumed (w c : Window) (site : Site) (ps saved out : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  packet : PacketData c out (m.update 0 c.ptr)
  parent : Stored m w.ptr ((ps.length : ℤ) :: ps)
  saved : Stored m (w.ptr+ps.length+1) saved
  link : m (c.ptr-1) = w.ptr
  flag : 0 < m 3 ↔ site.testsTag = false ∨ ∃ z : ℤ, m (c.ptr+1) = z ∧ 0 ≤ z

variable {w c : Window} {ps : List ℤ} {pg : ℕ}

def gapCells (w c : Window) (ps : List ℤ) (k : ℕ) : Finset ℕ :=
  Finset.Ico (w.ptr+ps.length+1+k) (c.ptr-1)

/-- The unused part of the spill page, with its contents at call time. -/
def Gap (w c : Window) (ps : List ℤ) (k : ℕ) (m : Memory) : HProp :=
  fun h => h = Heap.slice (gapCells w c ps k) m

private def parentCells (w : Window) (ps : List ℤ) (k : ℕ) : Finset ℕ :=
  cellRange w.ptr (ps.length+1) ∪ cellRange (w.ptr+ps.length+1) k

private def parkedCells (w c : Window) (ps : List ℤ) (k : ℕ) : Finset ℕ :=
  parentCells w ps k ∪ {c.ptr-1}

private def callCells (w c : Window) (ps : List ℤ) (k : ℕ) : Finset ℕ :=
  footprint c ∪ parkedCells w c ps k

private theorem regions (g : Geometry w c ps pg) {k : ℕ} (room : k+1 ≤ pg) (high : c.ptr ≤ w.hi) :
    Disjoint (cellRange w.ptr (ps.length+1)) (cellRange (w.ptr+ps.length+1) k) ∧
    Disjoint (parentCells w ps k) {c.ptr-1} ∧
    Disjoint (footprint c) (parkedCells w c ps k) ∧
    Disjoint (callCells w c ps k) (gapCells w c ps k) ∧
    callCells w c ps k ∪ gapCells w c ps k = footprint w := by
  have above := w.above
  have cp := g.ptr
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    first | apply Finset.disjoint_left.mpr; intro i | ext i
    simp only [cellRange, parentCells, parkedCells, callCells, gapCells, footprint, g.top,
      Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_range]
    omega

private theorem array_slice {base : ℕ} {xs : List ℤ} {mem : Memory}
    (h : ∀ i (hi : i < xs.length), mem (base+i) = xs[i]) :
    IsArray base xs (Heap.slice (cellRange base xs.length) mem) := by
  apply Heap.slice_congr
  intro j hj
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  have hk : k < xs.length := by omega
  simpa [hk] using h k hk

private theorem array_stored {m : Memory} {p : ℕ} {xs : List ℤ} (h : holds (IsArray p xs) m) :
    Stored m p xs :=
  fun _ hi => holds_read h (fun _ own => array_value own hi)

private theorem stored_update {m : Memory} {p : ℕ} {xs : List ℤ} (hp : 0 < p) (z : ℤ) :
    Stored (m.update 0 z) p xs ↔ Stored m p xs := by
  unfold Stored
  simp [Finsupp.update_apply,Nat.ne_of_gt hp]

/-- The staged memory splits into the frozen call precondition and the gap. -/
theorem staged_heap (g : Geometry w c ps pg) {saved ys : List ℤ} {m : Memory} {X : HProp}
    (room : saved.length+1 ≤ pg) (st : Staged w c ps saved ys m)
    (child : ∀ h, packet c ys h → X h) :
    (staged w c (X ∗ Parked w c ps saved) ∗ Gap w c ps saved.length m)
      (Heap.slice (footprint w) m) := by
  let view := m.update 0 c.ptr
  have above := w.above
  have cp := g.ptr
  have high : c.ptr ≤ w.hi := by
    have h := st.packet.room
    rw [g.top] at h
    omega
  have cuts := regions g room high
  have nz : ∀ i, 257 < i → view i = m i := fun i hi => by
    simp [view,Finsupp.update_apply,show i ≠ 0 by omega]
  have park : Parked w c ps saved (Heap.slice (parkedCells w c ps saved.length) view) := by
    have first : IsArray w.ptr ((ps.length : ℤ) :: ps)
        (Heap.slice (cellRange w.ptr (ps.length+1)) view) := by
      apply array_slice (xs := (ps.length : ℤ) :: ps)
      intro i hi
      rw [nz _ (by omega)]
      exact st.parent i hi
    have middle : IsArray (w.ptr+ps.length+1) saved
        (Heap.slice (cellRange (w.ptr+ps.length+1) saved.length) view) :=
      array_slice (fun i hi => by rw [nz _ (by omega)]; exact st.saved i hi)
    have back : ((c.ptr-1) ↦ₕ (w.ptr : ℤ)) (Heap.slice {c.ptr-1} view) :=
      Heap.slice_congr (fun i hi => by
        obtain rfl := Finset.mem_singleton.mp hi
        rw [nz _ (by omega)]
        exact st.link)
    change (_ ∗ _ ∗ _) _
    rw [← sep_assoc]
    exact slice_sep cuts.2.1 (slice_sep cuts.1 first middle) back
  have owns (i : ℕ) (hi : i < 258) : i ∈ callCells w c ps saved.length :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hi))
  have update : Function.update (Heap.slice (callCells w c ps saved.length) m) 0
      (some (c.ptr : ℤ)) = Heap.slice (callCells w c ps saved.length) view := by
    rw [update_slice (owns 0 (by decide))]
    congr 1
    funext i
    simp [view,Finsupp.update_apply,Function.update_apply]
  have stage : staged w c (X ∗ Parked w c ps saved)
      (Heap.slice (callCells w c ps saved.length) m) := by
    refine ⟨?_,?_,?_,?_⟩
    · simp [Heap.slice,owns 7 (by decide),st.childReg]
    · simp [Heap.slice,owns 8 (by decide),st.zero]
    · simp [Heap.slice,owns 0 (by decide),st.base]
    · exact update.symm ▸ (slice_sep cuts.2.2.1 (child _ st.packet.packet) park)
  rw [← cuts.2.2.2.2]
  exact slice_sep cuts.2.2.2.1 stage rfl

private theorem array_domain {p : ℕ} {xs : List ℤ} {h : Heap} (q : IsArray p xs h) :
    HasDomain h (cellRange p xs.length) := by
  rw [show h = _ from q]
  exact slice_domain _ _

private theorem sep_domain {A B : HProp} {d e : Finset ℕ} {h : Heap}
    (ad : ∀ l, A l → HasDomain l d) (bd : ∀ l, B l → HasDomain l e)
    (hs : (A ∗ B) h) : HasDomain h (d ∪ e) := by
  obtain ⟨l,r,hl,hr,_,rfl⟩ := hs
  intro i
  rw [Finset.mem_union,← ad l hl i,← bd r hr i]
  cases e : l i <;> simp [e]

private theorem parked_domain {saved : List ℤ} {h : Heap} (hp : Parked w c ps saved h) :
    HasDomain h (parkedCells w c ps saved.length) := by
  change (IsArray w.ptr ((ps.length : ℤ) :: ps) ∗
    IsArray (w.ptr+ps.length+1) saved ∗ ((c.ptr-1) ↦ₕ (w.ptr : ℤ))) h at hp
  rw [← sep_assoc] at hp
  exact sep_domain
    (fun _ hq => sep_domain (d := cellRange w.ptr (ps.length+1))
      (fun _ h => by simpa using array_domain h) (fun _ h => array_domain h) hq)
    (fun l h => by
      change l = Heap.slice {c.ptr-1} (fun _ => (w.ptr : ℤ)) at h
      rw [h]
      exact slice_domain _ _) hp

private theorem resumed_domain (g : Geometry w c ps pg) {site : Site} {saved out : List ℤ}
    {m : Memory} {h : Heap} (room : saved.length+1 ≤ pg) (high : c.ptr ≤ w.hi)
    (hs : (resumed site w c (packet c out ∗ Parked w c ps saved) ∗
      Gap w c ps saved.length m) h) : HasDomain h (footprint w) := by
  rw [← (regions g room high).2.2.2.2]
  apply sep_domain _ _ hs
  · intro l hl i
    have hd : HasDomain (Function.update l 0 (some (c.ptr : ℤ))) (callCells w c ps saved.length) :=
      sep_domain (fun _ h => packet_domain h) (fun _ h => parked_domain h) hl.1.2
    by_cases eq : i = 0
    · subst i
      have own : 0 ∈ callCells w c ps saved.length :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by decide)))
      simp [hl.1.1,own]
    · simpa only [Function.update_of_ne eq] using hd i
  · rintro l rfl
    exact slice_domain _ _

/-- Read the resumed heap back into raw memory facts and window ownership. -/
theorem resumed_raw (g : Geometry w c ps pg) {site : Site} {saved out : List ℤ} {F : HProp}
    {m u : Memory} (nonempty : out ≠ []) (room : saved.length+1 ≤ pg)
    (h : holds (resumed site w c (packet c out ∗ Parked w c ps saved) ∗
      (Gap w c ps saved.length m ∗ F)) u) :
    Owns w F u ∧ Resumed w c site ps saved out u := by
  have above := w.above
  have ca := c.above
  have left := holds_left h
  have plain : holds (resumed site w c (packet c out ∗ Parked w c ps saved) ∗ emp) u := by
    simpa using left
  have parts : holds (packet c out ∗ Parked w c ps saved) (u.update 0 c.ptr) := by
    simpa using holds_write plain (Q := packet c out ∗ Parked w c ps saved)
      (fun _ own => ⟨⟨_,own.1.1⟩,own.1.2⟩)
  have parkedData : holds (IsArray w.ptr ((ps.length : ℤ) :: ps) ∗
      IsArray (w.ptr+ps.length+1) saved ∗ ((c.ptr-1) ↦ₕ (w.ptr : ℤ))) (u.update 0 c.ptr) :=
    holds_right parts
  have data := packetData (holds_left parts)
  have high : c.ptr ≤ w.hi := by
    have h := data.room
    rw [g.top] at h
    omega
  have base := holds_read left (fun _ own => own.1.1)
  have back := point_value (holds_right (holds_right parkedData))
  refine ⟨?_,base,data,(stored_update (by omega) _).mp (array_stored (holds_left parkedData)),
    (stored_update (by omega) _).mp (array_stored (holds_left (holds_right parkedData))),
    by simpa [Finsupp.update_apply,show c.ptr-1 ≠ 0 by omega] using back,?_⟩
  · rw [← sep_assoc] at h
    exact holds_mono (sep_mono (fun _ hl => resumed_domain g room high hl) (fun _ hf => hf)) h
  · obtain ⟨d,view,flag,word,sign⟩ := left
    rw [holds_read (P := fun h => h 3 = some flag) ⟨d,word⟩ (fun _ g => g),sign]
    constructor
    · rintro (free | ⟨tag,cell,ok⟩)
      · exact Or.inl free
      · exact Or.inr ⟨tag,holds_read (P := fun h => h (c.ptr+1) = some tag) ⟨d,cell⟩
          (fun _ g => g),ok⟩
    · rintro (free | ⟨z,cell,ok⟩)
      · exact Or.inl free
      · have atTag : c.ptr+1 ∈ d := by
          by_contra hn
          have contained (h' : Heap) (rep : (packet c out ∗ Parked w c ps saved) h') :
              (h' (c.ptr+1)).isSome := by
            obtain ⟨l,r,lc,_,_,rfl⟩ := rep
            have dom := (packet_domain lc (c.ptr+1)).mpr (by
              have room := data.room
              have pos : 0 < out.length := List.length_pos_iff.mpr nonempty
              simp [footprint]; omega)
            cases hget : l (c.ptr+1) <;> simp_all
          have occupied := contained _ view.2
          simp [Heap.slice,hn] at occupied
        exact Or.inr ⟨z,by simp [Heap.slice,atTag,cell],ok⟩

/-- Two packets read from the same memory carry the same words. -/
theorem packet_words_unique {c : Window} {xs ys : List ℤ} {m : Memory}
    (hx : PacketData c xs m) (hy : PacketData c ys m) : xs = ys := by
  have len : xs.length = ys.length := by
    exact_mod_cast (hx.head.symm.trans hy.head)
  apply List.ext_getElem len
  intro i h₁ h₂
  exact (hx.word i h₁).symm.trans (hy.word i h₂)

theorem Resumed.unique {site : Site} {saved out out' : List ℤ} {m : Memory}
    (h : Resumed w c site ps saved out m) (h' : Resumed w c site ps saved out' m) : out = out' :=
  packet_words_unique h.packet h'.packet

/-- A wire call between raw staged and resumed memory, for any caller frame. -/
theorem call_usim (g : Geometry w c ps pg) {site : Site} {t : Text} {L : ℕ} {ys saved : List ℤ}
    {X : HProp} {model : Comp (List ℤ)} {dec : Memory → List ℤ}
    (comp : Component t ⟨Unit,List ℤ,fun _ => staged w c (X ∗ Parked w c ps saved),
        fun y => resumed site w c (packet c y ∗ Parked w c ps saved),dec,fun _ => model⟩ w L)
    (child : ∀ h, packet c ys h → X h) (room : saved.length+1 ≤ pg)
    (nonempty : ∀ y ∈ model.value.support, y ≠ []) (F : HProp) :
    USim w L (lowered t) (fun m => Owns w F m ∧ Staged w c ps saved ys m) model
      (fun y u => Owns w F u ∧ Resumed w c site ps saved y u) := by
  refine USim.ofFramed comp () ?_
  intro m hm
  refine ⟨Gap w c ps saved.length m ∗ F,?_,?_⟩
  · have h := hm.1.fill (staged_heap g room hm.2 child)
    rwa [sep_assoc] at h
  · intro y hy u hu
    exact resumed_raw g (nonempty y hy) room hu

end LinftySVP.Layered.Main.Impl.Basic
