import LinftySVP.Layered.Impl.Terminal.SeekGroup
import LinftySVP.Layered.Impl.Terminal.RowsEnd
import LinftySVP.Layered.Impl.Terminal.LightFound
import LinftySVP.Layered.Impl.Terminal.SeekLeft

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination
namespace GroupView

def fixedRegs : Finset ℕ := {145,146,147,150,151,152,240,241,242,243,244}
def scanBank : Finset ℕ := {4,25,103,104,106,107,108,109,110,111,112,140,141,153,154,155,156,
  157,158,159,160,161,162,163,164,178,235,245,ctl}
def scanWrites (s : ℕ) := scanBank ∪ mutableSlots s

variable {w : Window} {n L R : ℕ} {d : GroupView w n L R}

theorem outside_fixed {r s : ℕ} (low : 257 < s) (fix : r ∈ fixedRegs) : r ∉ scanWrites s := by
  have bound := Finset.mem_range.mp ((by decide : fixedRegs ⊆ Finset.range 257) fix)
  have disj : Disjoint fixedRegs scanBank := by decide
  exact Finset.notMem_union.mpr ⟨Finset.disjoint_left.mp disj fix,by simp [mutableSlots]; omega⟩

theorem outside_heap {s j : ℕ} (low : 257 < s) (heap : s ≤ j) (off : j ∉ mutableSlots s) : j ∉ scanWrites s := by
  have bound : scanBank ⊆ Finset.range 257 := by decide
  exact Finset.notMem_union.mpr ⟨fun h => by have := Finset.mem_range.mp (bound h); omega,off⟩

theorem Heap.framed {m u : Memory} (h : Heap d m) (f : SameOutside (scanWrites d.tables.spill) m u) : Heap d u :=
  h.keep (fun _ lo _ off => f _ (outside_heap d.tables.low lo off))

theorem includes (s : ℕ) :
    ({153}:Finset ℕ) ⊆ scanWrites s ∧ leftRegs ⊆ scanWrites s ∧ visitWrites s ⊆ scanWrites s ∧ foundWrites s ⊆ scanWrites s ∧
      heavyWrites s ⊆ scanWrites s ∧ rowEndWrites s ⊆ scanWrites s ∧ ctl ∈ scanWrites s := by
  have fromBank (a : Finset ℕ) (h : a ⊆ scanBank) : a ⊆ scanWrites s := h.trans Finset.subset_union_left
  have dyn (a : Finset ℕ) (h : a ⊆ mutableSlots s) : a ⊆ scanWrites s := h.trans Finset.subset_union_right
  have slotSet (j : ℕ) (h : j=s+4 ∨ j=s+5 ∨ j=s+6 ∨ j=s+24 ∨ j=s+25) : j ∈ mutableSlots s := by
    simpa only [mutableSlots,Finset.mem_insert,Finset.mem_singleton] using h
  have pairSlots : ({s+4,s+5,s+6}:Finset ℕ) ⊆ mutableSlots s := by
    intro j h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; apply slotSet; tauto
  have vslots : ({s+4,s+5,s+6,s+25}:Finset ℕ) ⊆ mutableSlots s := by
    intro j h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; apply slotSet; tauto
  have pending : pendingWrites s ⊆ scanWrites s := Finset.union_subset (fromBank pendingRegs (by decide)) (dyn _ pairSlots)
  have advance : advanceWrites s ⊆ scanWrites s := by
    intro j hj
    simp only [advanceWrites,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with h|h|h|h|h
    all_goals subst j
    all_goals first | exact Finset.mem_union_left _ (by decide : _ ∈ scanBank) | (apply Finset.mem_union_right scanBank; apply slotSet; tauto)
  have c : ({ctl}:Finset ℕ) ⊆ scanWrites s := fromBank _ (by decide)
  exact ⟨fromBank _ (by decide),fromBank _ (by decide),Finset.union_subset (fromBank visitRegs (by decide)) (dyn _ vslots),
    Finset.union_subset (Finset.union_subset (fromBank (({156}:Finset ℕ) ∪ probeRegs ∪ Light.writes) (by decide)) pending) c,
    Finset.union_subset (fromBank (heavyProbeRegs ∪ rankRegs ∪ Heavy.scratch ∪ {155}) (by decide)) pending,
    Finset.union_subset (Finset.union_subset (fromBank (({156}:Finset ℕ) ∪ heavyProbeRegs) (by decide)) advance) c,
    c (Finset.mem_singleton_self _)⟩

theorem Cursor.follow {m u : Memory} {i k j l : ℕ} (c : Cursor d i k m) (f : SameOutside (scanWrites d.tables.spill) m u)
    (addr : Advanced d.tables.spill (d.first+j) (d.position l) u) (live : u 178=1) : Cursor d j l u := by
  have same (r : ℕ) (h : r ∈ fixedRegs) := f r (outside_fixed d.tables.low h)
  exact ⟨⟨(same 240 (by decide)).trans c.restored.zero,(same 241 (by decide)).trans c.restored.one,
    (same 242 (by decide)).trans c.restored.two,(same 243 (by decide)).trans c.restored.three,(same 244 (by decide)).trans c.restored.spill⟩,
    addr.left,addr.rank,(same 145 (by decide)).trans c.mode,(same 146 (by decide)).trans c.records,
    (same 147 (by decide)).trans c.masks,(same 150 (by decide)).trans c.leftCount,(same 151 (by decide)).trans c.divide,
    (same 152 (by decide)).trans c.stop,live,addr.savedLeft,addr.savedRank⟩

structure Ticket (d : GroupView w n L R) (i k : ℕ) (m : Memory) : Prop where
  pair : ∃ (l : Fin L) (r : Fin R), Addresses d.tables.spill (d.lhs+l.val*d.stride) (d.rhs+r.val*d.stride) m
  row : m (d.tables.spill+24)=((d.first+i : ℕ):ℤ)
  pos : m (d.tables.spill+25)=(d.position k : ℤ)

end GroupView
end LinftySVP.Layered.Main.Impl.Terminal.Seek
