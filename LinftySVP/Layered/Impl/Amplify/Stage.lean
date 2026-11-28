import LinftySVP.Layered.Impl.Amplify.Run
import LinftySVP.Layered.Impl.Leaf.Copy

/-! Staging a call with an empty parked spill. The parent's live words lie
in the gap between its packet and the backlink; they are an exact frame of
the call, so their values survive it unchanged. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Calls
open Algorithm Structured Model Kit

open private domain_slice domain_union from LinftySVP.Layered.Impl.Kit

abbrev Stored := Leaf.Copy.Stored

/-- The whole footprint of a window, with arbitrary contents. -/
def Owned (w : Window) : HProp := fun h => ∃ m : Memory, h = Heap.slice (footprint w) m

def gapStart {a : Input} {i : Id} (p : Request a i) (w : Window) := w.ptr+p.payload.length+1
def gapCells {a : Input} {i : Id} (p : Request a i) (w c : Window) : Finset ℕ :=
  Finset.Ico (gapStart p w) (c.ptr-1)

theorem owned_domain {w : Window} {h : Heap} (own : Owned w h) : HasDomain h (footprint w) := by
  obtain ⟨m,rfl⟩ := own
  exact domain_slice _ _

theorem owned_keep {w : Window} {F : HProp} {m u : Memory} (hs : holds (Owned w ∗ F) m)
    (same : SameOutside (footprint w) m u) : holds (Owned w ∗ F) u :=
  replaceSlice hs (fun _ h => owned_domain h) same ⟨u,rfl⟩

theorem owned_keep_sub {w : Window} {F : HProp} {m u : Memory} {d : Finset ℕ}
    (hs : holds (Owned w ∗ F) m) (sub : d ⊆ footprint w) (same : SameOutside d m u) :
    holds (Owned w ∗ F) u :=
  owned_keep hs (same.mono sub)

private theorem stored_slice {m : Memory} {p : ℕ} {xs : List ℤ} (h : Stored m p xs) :
    IsArray p xs (Heap.slice (cellRange p xs.length) m) := by
  apply Heap.slice_congr
  intro j hj
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  have ix : i < xs.length := by omega
  simpa [ix] using h i ix

private theorem holds_stored {m : Memory} {p : ℕ} {xs : List ℤ} (h : holds (IsArray p xs) m) :
    Stored m p xs :=
  fun _ hi => holds_read h (fun _ own => array_value own hi)

private theorem swap_base (D : Finset ℕ) (h0 : 0 ∈ D) (c : Window) (m : Memory) :
    Function.update (Heap.slice D m) 0 (some (c.ptr : ℤ)) = Heap.slice D (m.update 0 c.ptr) := by
  funext i
  by_cases h : i = 0
  · subst i; simp [Heap.slice,h0]
  · simp [Heap.slice,Finsupp.update_apply,h]

/-- The parked words of an empty spill: the parent packet and the backlink. -/
theorem parked_slice {a : Input} {i : Id} (p : Request a i) (w c : Window) (m : Memory)
    (input : Stored m w.ptr ((p.payload.length : ℤ)::p.payload)) (link : m (c.ptr-1) = w.ptr)
    (gap : gapStart p w < c.ptr) :
    parked p w c [] (Heap.slice (cellRange w.ptr (p.payload.length+1) ∪
      (cellRange (gapStart p w) 0 ∪ {c.ptr-1})) m) := by
  have d1 : Disjoint (cellRange w.ptr (p.payload.length+1)) (cellRange (gapStart p w) 0 ∪ {c.ptr-1}) := by
    apply Finset.disjoint_left.mpr
    simp only [cellRange,gapStart,Finset.mem_Ico,Finset.mem_union,Finset.mem_singleton] at *
    omega
  have d2 : Disjoint (cellRange (gapStart p w) 0) {c.ptr-1} := by
    simp [cellRange]
  have front : IsArray w.ptr ((p.payload.length : ℤ)::p.payload)
      (Heap.slice (cellRange w.ptr (p.payload.length+1)) m) := by
    simpa using stored_slice input
  have empty : IsArray (gapStart p w) [] (Heap.slice (cellRange (gapStart p w) 0) m) := by
    funext x
    simp [Heap.slice,cellRange]
  exact slice_sep d1 front (slice_sep d2 empty
    (Heap.slice_congr (by intro j hj; obtain rfl := Finset.mem_singleton.mp hj; exact link)))

/-- All owned cells of a staged call: the child packet, the parked parent and
the exact gap. -/
theorem stage_slice {a : Input} {i j : Id} (p : Request a i) (q : Request a j) (w c : Window) (m : Memory)
    (gap : gapStart p w < c.ptr) (top : c.hi = w.hi) (sz : sized c a q.levels q.payload)
    (base : m 0 = w.ptr) (child : m 7 = c.ptr) (zero : m 8 = 0) (link : m (c.ptr-1) = w.ptr)
    (input : Stored m w.ptr ((p.payload.length : ℤ)::p.payload))
    (packet : PacketData c q.payload (m.update 0 c.ptr)) :
    (staged w c (q.input c ∗ parked p w c []) ∗ exactCells (gapCells p w c) m)
      (Heap.slice (footprint w) m) := by
  have above := w.above
  have cab := c.above
  have room := packet.room
  let P := cellRange w.ptr (p.payload.length+1) ∪ (cellRange (gapStart p w) 0 ∪ {c.ptr-1})
  let D := footprint c ∪ P
  have low : w.ptr < c.ptr := by unfold gapStart at gap; omega
  have split : footprint w = D ∪ gapCells p w c := by
    ext x
    simp only [D,P,footprint,gapCells,gapStart,cellRange,top,Finset.mem_union,Finset.mem_range,
      Finset.mem_Ico,Finset.mem_singleton]
    unfold gapStart at gap; omega
  have disjDG : Disjoint D (gapCells p w c) := by
    apply Finset.disjoint_left.mpr
    simp only [D,P,footprint,gapCells,gapStart,cellRange,Finset.mem_union,Finset.mem_range,
      Finset.mem_Ico,Finset.mem_singleton]
    unfold gapStart at gap; omega
  have disjCP : Disjoint (footprint c) P := by
    apply Finset.disjoint_left.mpr
    simp only [P,footprint,gapStart,cellRange,Finset.mem_union,Finset.mem_range,
      Finset.mem_Ico,Finset.mem_singleton]
    unfold gapStart at gap; omega
  have h0 : 0 ∈ D := Finset.mem_union_left _ (by simp [footprint])
  have h7 : 7 ∈ D := Finset.mem_union_left _ (by simp [footprint])
  have h8 : 8 ∈ D := Finset.mem_union_left _ (by simp [footprint])
  have keepP : ∀ x ∈ P, (m.update 0 c.ptr) x = m x := by
    intro x hx
    have : x ≠ 0 := by
      simp only [P,gapStart,cellRange,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton] at hx
      omega
    simp [Finsupp.update_apply,this]
  have parkedPart : parked p w c [] (Heap.slice P (m.update 0 c.ptr)) := by
    have eq : Heap.slice P (m.update 0 c.ptr) = Heap.slice P m := by
      funext x
      by_cases hx : x ∈ P
      · simp [Heap.slice,hx,keepP x hx]
      · simp [Heap.slice,hx]
    rw [eq]; exact parked_slice p w c m input link gap
  have staged_part : staged w c (q.input c ∗ parked p w c []) (Heap.slice D m) := by
    refine ⟨by simp [Heap.slice,h7,child],by simp [Heap.slice,h8,zero],by simp [Heap.slice,h0,base],?_⟩
    rw [swap_base D h0 c m]
    exact slice_sep disjCP ⟨sz,packet.packet⟩ parkedPart
  rw [split]
  exact slice_sep disjDG staged_part rfl

/-- Stage a call from an owned footprint, retaining the caller's frame. -/
theorem stage {a : Input} {i j : Id} (p : Request a i) (q : Request a j) (w c : Window) (m : Memory)
    {F : HProp} (own : holds (Owned w ∗ F) m)
    (gap : gapStart p w < c.ptr) (top : c.hi = w.hi) (sz : sized c a q.levels q.payload)
    (base : m 0 = w.ptr) (child : m 7 = c.ptr) (zero : m 8 = 0) (link : m (c.ptr-1) = w.ptr)
    (input : Stored m w.ptr ((p.payload.length : ℤ)::p.payload))
    (packet : PacketData c q.payload (m.update 0 c.ptr)) :
    holds (staged w c (q.input c ∗ parked p w c []) ∗ (exactCells (gapCells p w c) m ∗ F)) m := by
  rw [← sep_assoc]
  exact replaceSlice own (fun _ h => owned_domain h) (SameOutside.refl _ m)
    (stage_slice p q w c m gap top sz base child zero link input packet)

private theorem array_domain {p : ℕ} {xs : List ℤ} {h : Heap} (a : IsArray p xs h) :
    HasDomain h (cellRange p xs.length) := by
  rw [show h = _ from a]
  exact domain_slice _ _

private theorem parked_domain {a : Input} {i : Id} (p : Request a i) (w c : Window) {h : Heap}
    (gap : gapStart p w < c.ptr) (hp : parked p w c [] h) :
    HasDomain h (Finset.Ico w.ptr (gapStart p w) ∪ {c.ptr-1}) := by
  obtain ⟨x,y,hx,⟨u,v,hu,hv,_,rfl⟩,_,rfl⟩ := hp
  have point : HasDomain v {c.ptr-1} := by rw [show v = _ from hv]; exact domain_slice _ _
  convert (domain_union (array_domain hx) (domain_union (array_domain hu) point)) using 1
  ext j
  simp only [gapStart,List.length_cons,List.length_nil,cellRange,Finset.mem_Ico,Finset.mem_union,
    Finset.mem_singleton] at *
  omega

/-- The heap of a resumed call together with the exact gap is the whole footprint. -/
theorem resumed_domain {a : Input} {i : Id} {site : Site} (p : Request a i) (w c : Window) (m₀ : Memory)
    {h : Heap} {out : List ℤ} (gap : gapStart p w < c.ptr) (top : c.hi = w.hi) (fit : c.ptr ≤ w.hi)
    (hp : (resumed site w c (packet c out ∗ parked p w c []) ∗ exactCells (gapCells p w c) m₀) h) :
    HasDomain h (footprint w) := by
  obtain ⟨r,g,⟨⟨ptr,part⟩,_⟩,hg,disj,rfl⟩ := hp
  obtain ⟨body,park,hd,hh,_,eq⟩ := part
  have rdom : HasDomain r (footprint c ∪ (Finset.Ico w.ptr (gapStart p w) ∪ {c.ptr-1})) := by
    intro j
    by_cases zero : j = 0
    · subst j; simp [ptr,footprint]
    · have := (domain_union (packet_domain hd) (parked_domain p w c gap hh)) j
      rw [← eq] at this
      simpa [Function.update_of_ne zero] using this
  have gdom : HasDomain g (gapCells p w c) := by rw [show g = _ from hg]; exact domain_slice _ _
  have all := domain_union rdom gdom
  have low : w.ptr < c.ptr := by unfold gapStart at gap; omega
  have cab := c.above
  convert all using 1
  ext j
  simp only [footprint,gapCells,gapStart,top,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,
    Finset.mem_singleton]
  unfold gapStart at gap; omega

/-- Facts read back after a call returns a packet at the child window. -/
structure Returned {a : Input} {i : Id} (p : Request a i) (w c : Window) (out : List ℤ)
    (m₀ m : Memory) : Prop where
  base : m 0 = w.ptr
  child : PacketData c out (m.update 0 c.ptr)
  input : Stored m w.ptr ((p.payload.length : ℤ)::p.payload)
  link : m (c.ptr-1) = w.ptr
  gap : ∀ x ∈ gapCells p w c, m x = m₀ x

theorem unstage {a : Input} {i : Id} {site : Site} (p : Request a i) (w c : Window) {out : List ℤ}
    {m₀ m : Memory} {F : HProp} (gap : gapStart p w < c.ptr) (top : c.hi = w.hi) (fit : c.ptr ≤ w.hi)
    (h : holds (resumed site w c (packet c out ∗ parked p w c []) ∗
      (exactCells (gapCells p w c) m₀ ∗ F)) m) :
    Returned p w c out m₀ m ∧ holds (Owned w ∗ F) m := by
  have view := holds_left h
  have viewE : holds (resumed site w c (packet c out ∗ parked p w c []) ∗ emp) m := by simpa using view
  have parts : holds (packet c out ∗ parked p w c []) (m.update 0 c.ptr) := by
    simpa using holds_write viewE (Q := packet c out ∗ parked p w c [])
      (fun _ own => ⟨⟨_,own.1.1⟩,own.1.2⟩)
  have caller := holds_right parts
  have above := w.above
  have cab := c.above
  have low : 0 < w.ptr := by omega
  have input : Stored m w.ptr ((p.payload.length : ℤ)::p.payload) := by
    intro j hj
    have := (holds_stored (holds_left caller)) j hj
    rw [Finsupp.update_apply,if_neg (by omega)] at this
    exact this
  have linkU := point_value (holds_right (holds_right caller))
  obtain ⟨d,hd⟩ := holds_left (holds_right h)
  have gapVals : ∀ x ∈ gapCells p w c, m x = m₀ x := by
    intro x hx
    have e := congrFun hd x
    by_cases xd : x ∈ d
    · simpa [Heap.slice,xd,hx] using e
    · simp [Heap.slice,xd,hx] at e
  refine ⟨⟨holds_read view (fun _ own => own.1.1),packetData (holds_left parts),input,?_,gapVals⟩,?_⟩
  · simpa [Finsupp.update_apply,show c.ptr-1 ≠ 0 by omega] using linkU
  · rw [← sep_assoc] at h
    exact replaceSlice h (fun _ hh => resumed_domain p w c m₀ gap top fit hh) (SameOutside.refl _ m) ⟨m,rfl⟩

end LinftySVP.Layered.Main.Impl.Calls
