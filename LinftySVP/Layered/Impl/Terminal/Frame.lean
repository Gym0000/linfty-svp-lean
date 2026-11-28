import LinftySVP.Layered.Impl.Terminal.Calls
import LinftySVP.Layered.Impl.Terminal.Packet
import LinftySVP.Layered.Impl.Merge.Frame

/-! Exact ownership before and after both C10 calls. The saved slice includes
the actual scratch words, including unused words of unrestricted width. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Frame
open Algorithm Structured Model Kit

open private stored_array array_stored stored_update swapBase from LinftySVP.Layered.Impl.Merge.Frame

def spill {a : Input} (p : Request a .terminal) (w : Window) := w.ptr+p.payload.length+1

def saved {a : Input} (p : Request a .terminal) (w c : Window) (m : Memory) :=
  readArray m (spill p w) (c.ptr-1-spill p w)

theorem saved_room {a : Input} (p : Request a .terminal) (w : Window) (m : Memory) :
    let c := childWindow p w (Site.spill p)
    (saved p w c m).length+1 ≤ Site.spill p*page a.n a.S := by
  cases p
  simp only [saved,readArray,List.length_ofFn,childWindow,Window.atOffset,spill,Site.spill,Nat.one_mul]
  have pos : 0 < page a.n a.S := by unfold page pageFactor; positivity
  omega

private theorem splitPark {a : Input} (p : Request a .terminal) (w c : Window) (m : Memory)
    (front : Packet.Stored m w.ptr ((p.payload.length : ℤ)::p.payload)) (back : m (c.ptr-1) = w.ptr)
    (gap : spill p w < c.ptr) :
    parked p w c (saved p w c m) (Heap.slice (Finset.Ico w.ptr c.ptr) m) := by
  let frontSet := cellRange w.ptr (p.payload.length+1)
  let scratch := cellRange (spill p w) (saved p w c m).length
  have eqn : Finset.Ico w.ptr c.ptr = frontSet ∪ (scratch ∪ {c.ptr-1}) := by
    ext i
    simp only [frontSet,scratch,saved,readArray,List.length_ofFn,cellRange,Finset.mem_Ico,
      Finset.mem_union,Finset.mem_singleton,spill] at *
    omega
  have first : Disjoint frontSet (scratch ∪ {c.ptr-1}) := by
    apply Finset.disjoint_left.mpr
    simp only [frontSet,scratch,cellRange,Finset.mem_Ico,Finset.mem_union,Finset.mem_singleton,spill] at *
    omega
  have second : Disjoint scratch {c.ptr-1} := by
    apply Finset.disjoint_left.mpr
    simp only [scratch,saved,readArray,List.length_ofFn,cellRange,Finset.mem_Ico,Finset.mem_singleton]
    omega
  have actual : Merge.Frame.Stored m (spill p w) (saved p w c m) := by
    simp [Merge.Frame.Stored,saved,readArray]
  rw [eqn]
  exact slice_sep first (stored_array front) (slice_sep second (stored_array actual)
    (Heap.slice_congr (fun i hi => by obtain rfl := Finset.mem_singleton.mp hi; exact back)))

theorem staged_packet {a : Input} (p : Request a .terminal) {i : Id} (q : Request a i) (w c : Window)
    (m : Memory) (gap : spill p w < c.ptr) (top : c.hi = w.hi) (sz : sized c a q.levels q.payload)
    (parent : m 0 = w.ptr) (child : m 7 = c.ptr) (zero : m 8 = 0) (link : m (c.ptr-1) = w.ptr)
    (input : Packet.Stored m w.ptr ((p.payload.length : ℤ)::p.payload))
    (packet : PacketData c q.payload (m.update 0 c.ptr)) :
    staged w c (q.input c ∗ parked p w c (saved p w c m)) (Heap.slice (footprint w) m) := by
  have above := w.above
  have low : 0 < spill p w := by unfold spill; omega
  have front := (stored_update (show 0 < w.ptr by omega) (c.ptr : ℤ)).mpr input
  have back : (m.update 0 c.ptr) (c.ptr-1) = w.ptr := by
    simp [Finsupp.update_apply,show c.ptr-1 ≠ 0 by have := c.above; omega,link]
  have keep : saved p w c (m.update 0 c.ptr) = saved p w c m := by
    simp [saved,readArray,Finsupp.update_apply,Nat.ne_of_gt low]
  have lower : w.ptr < c.ptr := by unfold spill at gap; omega
  have room := packet.room
  have eqn : footprint w = footprint c ∪ Finset.Ico w.ptr c.ptr := by
    ext i; simp [footprint,top]; omega
  have disjoint : Disjoint (footprint c) (Finset.Ico w.ptr c.ptr) := by
    apply Finset.disjoint_left.mpr
    simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]; omega
  refine ⟨by simp [Heap.slice,footprint,child],by simp [Heap.slice,footprint,zero],
    by simp [Heap.slice,footprint,parent],?_⟩
  rw [swapBase,eqn,← keep]
  exact slice_sep disjoint ⟨sz,packet.packet⟩ (splitPark p w c _ front back gap)

structure Return {a : Input} (p : Request a .terminal) (w c : Window) (savedWords out : List ℤ) (m : Memory) : Prop where
  parent : m 0 = w.ptr
  child : PacketData c out (m.update 0 c.ptr)
  input : Packet.Stored m w.ptr ((p.payload.length : ℤ)::p.payload)
  workspace : Packet.Stored m (spill p w) savedWords
  back : m (c.ptr-1) = w.ptr

theorem read_return {a : Input} {site : Site} {p : Request a .terminal} {w c : Window}
    {savedWords out : List ℤ} {m : Memory}
    (h : holds (resumed site w c (packet c out ∗ parked p w c savedWords)) m) :
    Return p w c savedWords out m := by
  have view : holds (resumed site w c (packet c out ∗ parked p w c savedWords) ∗ emp) m := by simpa using h
  have parts : holds (packet c out ∗ parked p w c savedWords) (m.update 0 c.ptr) := by
    simpa using holds_write view (Q := packet c out ∗ parked p w c savedWords)
      (fun _ own => ⟨⟨_,own.1.1⟩,own.1.2⟩)
  have caller := holds_right parts
  have low := w.above
  have pos : 0 < spill p w := by unfold spill; omega
  refine ⟨holds_read h (fun _ own => own.1.1),packetData (holds_left parts),
    (stored_update (by omega) _).mp (array_stored (holds_left caller)),
    (stored_update pos _).mp (array_stored (holds_left (holds_right caller))),?_⟩
  simpa [Finsupp.update_apply,show c.ptr-1 ≠ 0 by have := c.above; omega] using
    point_value (holds_right (holds_right caller))

end LinftySVP.Layered.Main.Impl.Terminal.Frame
