import LinftySVP.Layered.Impl.Terminal.SeekGroup

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination
variable {w : Window} {n L R : ℕ} {d : GroupView w n L R}

/-- The static inputs shared by both arms, before the heavy table is constructed. -/
structure Inputs (d : GroupView w n L R) (m : Memory) : Prop where
  slots : ∀ e ∈ d.tables.bindings, m (d.tables.spill+e.1)=(e.2 : ℤ)
  start : m (d.tables.spill+21)=d.first
  style : m (d.tables.spill+26)=d.bit
  lhs : m (d.tables.spill+12)=d.lhs
  rhs : m (d.tables.spill+13)=d.rhs
  stride : m (d.tables.spill+2)=d.stride
  ids : ∀ j : Fin d.lefts.length, m (d.storage.records+2*(d.first+j.val)+1)=(d.lefts[j.val].val : ℤ)
  masks : ∀ i : Fin L, m (d.storage.masks+i.val)=((d.leftMask i).val : ℤ)
  right : Stable.InputRows d.rights d.storage d.rightMask m

theorem Inputs.finish {m : Memory} (a : Inputs d m) (roots : d.light=false → Heavy.Builder.Built d.tables d.rightMask m) : Heap d m :=
  ⟨a.slots,a.start,a.style,a.lhs,a.rhs,a.stride,a.ids,a.masks,a.right,roots⟩
theorem Heap.inputs {m : Memory} (a : Heap d m) : Inputs d m := ⟨a.slots,a.start,a.style,a.lhs,a.rhs,a.stride,a.ids,a.masks,a.right⟩

theorem Inputs.transport {m u : Memory} (h : Inputs d m)
    (slots : ∀ j < 44, j≠3 → u (d.tables.spill+j)=m (d.tables.spill+j))
    (tables : ∀ j, d.storage.records ≤ j → j < d.tables.counts → u j=m j) : Inputs d u := by
  have recs := d.storage.recordEnd; have masks := d.tables.afterMasks
  have left := d.leftCount
  refine ⟨?_,(slots 21 (by decide) (by decide)).trans h.start,(slots 26 (by decide) (by decide)).trans h.style,
    (slots 12 (by decide) (by decide)).trans h.lhs,(slots 13 (by decide) (by decide)).trans h.rhs,(slots 2 (by decide) (by decide)).trans h.stride,?_,?_,?_⟩
  · intro e he; have off := List.mem_map_of_mem (f := Prod.fst) he
    simp [Heavy.Builder.Page.bindings] at off
    exact (slots e.1 (by omega) (by omega)).trans (h.slots e he)
  · intro j; have ix := j.isLt
    exact (tables (d.storage.records+2*(d.first+j.val)+1) (by omega) (by omega)).trans (h.ids j)
  · intro i; have ix := i.isLt
    exact (tables (d.storage.masks+i.val) (by omega) (by omega)).trans (h.masks i)
  · refine ⟨fun j => ?_,fun i => ?_⟩
    · have ix := j.isLt
      exact (tables (d.storage.records+(d.first+d.lefts.length+j.val)*2+1) (by omega) (by omega)).trans (h.right.ids j)
    · have ix := i.isLt
      exact (tables (d.storage.masks+(d.storage.leftSize+i.val)) (by omega) (by omega)).trans (h.right.masks i)

theorem Heap.parked {m u : Memory} (h : Heap d m)
    (slots : ∀ j < 44, j≠3 → u (d.tables.spill+j)=m (d.tables.spill+j))
    (tables : ∀ j, d.storage.records ≤ j → j < d.top → u j=m j) : Heap d u := by
  have rowEnd := d.storage.recordEnd
  have ms := d.tables.afterMasks
  have co := (Nat.le_add_right ..).trans d.tables.countEnd
  have off := (Nat.le_add_right ..).trans d.storage.offsetEnd
  have ids := (Nat.le_add_right ..).trans d.tables.idSpace
  have cap : d.tables.links < d.top := by
    change d.tables.links < d.tables.links+3*((n+1)*2^n); have extra : 0 < 3*((n+1)*2^n) := by positivity
    omega
  apply (h.inputs.transport slots (fun j lo hi => tables j lo (by omega))).finish
  intro heavy v same
  exact h.built heavy v (fun j lo hi => (same j lo hi).trans (tables j (by change d.tables.counts ≤ j at lo; omega) hi))

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
