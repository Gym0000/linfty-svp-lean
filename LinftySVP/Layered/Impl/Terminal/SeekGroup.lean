import LinftySVP.Layered.Impl.Terminal.HeavyGroupRows
import LinftySVP.Layered.Impl.Terminal.HeavyBuildRun
import LinftySVP.Layered.Impl.Terminal.GroupReservation
import LinftySVP.Layered.Impl.Terminal.HeavyRankFound

/-! The fixed heap and the two live cursors of a group. Moving a cursor
or publishing a pair touches five spill slots. All occurrence records,
masks and heavy links are accounted for before the next seek. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination

structure GroupView (w : Window) (n L R : ℕ) where
  first : ℕ
  lefts : List (Fin L)
  rights : List (Fin R)
  rightUnique : rights.Nodup
  storage : Stable.Arena w R (2^n) (first+lefts.length) rights.length
  tables : Heavy.Builder.Page storage
  dimension : tables.depth=n
  leftCount : storage.leftSize=L
  lhs : ℕ
  rhs : ℕ
  stride : ℕ
  strideFit : stride ≤ w.hi
  leftRoom : lhs+L*stride ≤ w.hi
  rightRoom : rhs+R*stride ≤ w.hi
  leftMask : Fin L → Fin (2^n)
  rightMask : Fin R → Fin (2^n)
  light : Bool

variable {w : Window} {n L R : ℕ}
namespace GroupView

def bit (d : GroupView w n L R) : ℕ := if d.light then 1 else 0
def divide (d : GroupView w n L R) := d.first+d.lefts.length
def stop (d : GroupView w n L R) := d.divide+d.rights.length
def position (d : GroupView w n L R) (k : ℕ) := d.divide*d.bit+k
def top (d : GroupView w n L R) := Heavy.linkBase (Heavy.Builder.arena d.tables) (n+1)
def mutableSlots (s : ℕ) : Finset ℕ := {s+4,s+5,s+6,s+24,s+25}

structure Heap (d : GroupView w n L R) (m : Memory) : Prop where
  slots : ∀ e ∈ d.tables.bindings, m (d.tables.spill+e.1)=(e.2 : ℤ)
  start : m (d.tables.spill+21)=d.first
  style : m (d.tables.spill+26)=d.bit
  lhs : m (d.tables.spill+12)=d.lhs
  rhs : m (d.tables.spill+13)=d.rhs
  stride : m (d.tables.spill+2)=d.stride
  ids : ∀ j : Fin d.lefts.length, m (d.storage.records+2*(d.first+j.val)+1)=(d.lefts[j.val].val : ℤ)
  masks : ∀ i : Fin L, m (d.storage.masks+i.val)=((d.leftMask i).val : ℤ)
  right : Stable.InputRows d.rights d.storage d.rightMask m
  built : d.light=false → Heavy.Builder.Built d.tables d.rightMask m

theorem Heap.keep {d : GroupView w n L R} {m u : Memory} (h : Heap d m)
    (same : ∀ j, d.tables.spill ≤ j → j < d.top → j ∉ mutableSlots d.tables.spill → u j=m j) : Heap d u := by
  have start := d.tables.before; have recs := d.storage.recordEnd; have mask := d.tables.afterMasks; have counts := d.tables.countEnd
  have offset := d.storage.offsetEnd; have ids := d.tables.idSpace
  have left : d.storage.leftSize=L := d.leftCount
  have lt : d.tables.links < d.top := by
    change d.tables.links < d.tables.links+3*((n+1)*2^n); have extra : 0 < 3*((n+1)*2^n) := by positivity
    omega
  have co : d.tables.counts ≤ d.storage.offsets := (Nat.le_add_right ..).trans counts
  have oi : d.storage.offsets ≤ d.storage.ids := (Nat.le_add_right ..).trans offset
  have il : d.storage.ids ≤ d.tables.links := (Nat.le_add_right ..).trans ids
  have tableBound : d.tables.counts < d.top := (co.trans (oi.trans il)).trans_lt lt
  have templ (k : ℕ) (bound : k < 44) (off : k≠4 ∧ k≠5 ∧ k≠6 ∧ k≠24 ∧ k≠25) : u (d.tables.spill+k)=m (d.tables.spill+k) :=
    same _ (by omega) (by omega) (by simp [mutableSlots]; omega)
  have data (j : ℕ) (lo : d.storage.records ≤ j) (hi : j < d.top) := same j (by omega) hi (by simp [mutableSlots]; omega)
  refine ⟨?_,(templ _ (by decide) (by decide)).trans h.start,(templ _ (by decide) (by decide)).trans h.style,
    (templ _ (by decide) (by decide)).trans h.lhs,(templ _ (by decide) (by decide)).trans h.rhs,
    (templ _ (by decide) (by decide)).trans h.stride,?_,?_,?_,?_⟩
  · intro e he
    have where_ := List.mem_map_of_mem (f := Prod.fst) he
    simp [Heavy.Builder.Page.bindings] at where_
    exact (templ e.1 (by omega) (by omega)).trans (h.slots e he)
  · intro j
    have jj := j.isLt
    change u (d.storage.records+2*(d.first+j.val)+1)=_
    exact (data _ (by omega) (by omega)).trans (h.ids j)
  · intro i
    have ii := i.isLt
    change u (d.storage.masks+i.val)=_
    exact (data _ (by omega) (by omega)).trans (h.masks i)
  · refine ⟨fun i => ?_,fun i => ?_⟩
    · have ii := i.isLt
      change u (d.storage.records+(d.first+d.lefts.length+i.val)*2+1)=_
      exact (data _ (by omega) (by omega)).trans (h.right.ids i)
    · have ii := i.isLt
      change u (d.storage.masks+(d.storage.leftSize+i.val))=_
      exact (data _ (by omega) (by omega)).trans (h.right.masks i)
  · intro heavy v later
    apply h.built heavy v
    intro j lo hi
    change d.tables.counts ≤ j at lo
    exact (later j lo hi).trans (data j (by omega) hi)

structure Cursor (d : GroupView w n L R) (i k : ℕ) (m : Memory) : Prop where
  restored : Bootstrap.Restored d.tables.spill m
  row : m 140=((d.first+i : ℕ):ℤ)
  position : m 141=(d.position k : ℤ)
  mode : m 145=d.bit
  records : m 146=d.storage.records
  masks : m 147=d.storage.masks
  leftCount : m 150=L
  divide : m 151=d.divide
  stop : m 152=d.stop
  live : m 178=1
  savedRow : m (d.tables.spill+24)=((d.first+i : ℕ):ℤ)
  savedPosition : m (d.tables.spill+25)=(d.position k : ℤ)

end GroupView
end LinftySVP.Layered.Main.Impl.Terminal.Seek
