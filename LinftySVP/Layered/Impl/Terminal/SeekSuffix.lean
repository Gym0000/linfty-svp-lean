import LinftySVP.Layered.Impl.Terminal.SeekRows
import LinftySVP.Layered.Impl.Terminal.FuelPath
import LinftySVP.Layered.Impl.Terminal.FirstGroupNext

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Directory Search.Terminal
open private Termination.ready_transfer from LinftySVP.Layered.Impl.Terminal.FirstGroupNext

variable {w : Window} {n L R : ℕ}

structure Remainder (d : GroupView w n L R) (fee dst : ℕ) (tail : List Radix.Record) (m : Memory) : Prop where
  next : m (d.tables.spill+20)=d.stop
  total : m (d.tables.spill+30)=((d.stop+tail.length : ℕ):ℤ)
  rate : m (d.tables.spill+8)=fee
  incumbent : m (d.tables.spill+1)=dst
  records : Sort.Pairs m (d.storage.records+2*d.stop) tail

theorem Remainder.framed {d : GroupView w n L R} {fee dst : ℕ} {xs : List Radix.Record} {m u : Memory}
    (h : Remainder d fee dst xs m) (f : SameOutside (scanWrites d.tables.spill) m u) : Remainder d fee dst xs u := by
  have low := d.tables.low; have before := d.tables.before
  have keep (j : ℕ) (lo : d.tables.spill ≤ j) (ne : j ∉ mutableSlots d.tables.spill) := f j (outside_heap low lo ne)
  have slot (k : ℕ) (other : k=20 ∨ k=30 ∨ k=8 ∨ k=1) := keep (d.tables.spill+k) (by omega) (by simp [mutableSlots]; omega)
  exact ⟨(slot 20 (by decide)).trans h.next,(slot 30 (by decide)).trans h.total,(slot 8 (by decide)).trans h.rate,
    (slot 1 (by decide)).trans h.incumbent,h.records.keep (fun j lo _ => keep j (by omega) (by simp [mutableSlots]; omega))⟩

theorem begins_back {s n idx L fee dst stride : ℕ} {xs : List Radix.Record} {m : Memory}
    (b : GroupCount.Begins s n idx L fee dst stride xs m) (low : 257 < s) : GroupCount.Begins s n idx L fee dst stride xs (m.update ctl 1) := by
  cases xs with
  | nil =>
    obtain ⟨a,c,d,e⟩ := b
    exact ⟨by simpa [Finsupp.update_apply,show ctl=256 by rfl] using a,by simpa [Finsupp.update_apply,show ctl=256 by rfl] using c,
      by simpa [Finsupp.update_apply,show ctl=256 by rfl] using d,by simpa [Finsupp.update_apply,show ctl=256 by rfl] using e⟩
  | cons x xs => exact ⟨Termination.ready_transfer b.1 low,b.2⟩

theorem begin_suffix {d : GroupView w n L R} {k fee dst : ℕ} {xs : List Radix.Record} {m : Memory}
    (h : Heap d m) (c : Cursor d d.lefts.length k m) (suffix : Remainder d fee dst xs m) :
    ∃ u t, FuelPath (.whilePos 178 NoPairs.stepBody) m u t ∧ t ≤ 21*xs.length+75 ∧
      SameOutside (scanWrites d.tables.spill ∪ GroupCount.beginWrites d.tables.spill) m u ∧
      GroupCount.Begins d.tables.spill n d.stop L fee dst d.stride xs u := by
  let s := d.tables.spill
  have lower : 257 < s := d.tables.low
  have before : s+44 ≤ d.storage.records := d.tables.before
  let t := m.update 153 0
  have eq : m 151=m 140 := c.divide.trans c.row.symm
  have cmp : RawPath (.atom (.sub 153 151 140)) m t 1 := by
    simpa [t,Named.Op.lower,bank,Op.eval,eq] using RawPath.atom m (.sub 153 151 140) (by intro r bad; cases bad)
  let y := t.update 178 0
  have flag : RawPath (Machine.set 178 0) t y 1 := RawPath.atom _ _ (by intro r bad; cases bad)
  have f : SameOutside ({153,178}:Finset ℕ) m y := ((SameOutside.refl _ _).update (a := 153) (by simp) 0).update (by simp) 0
  have inFrame := f.mono (show ({153,178}:Finset ℕ) ⊆ scanWrites s from (by decide : ({153,178}:Finset ℕ) ⊆ scanBank).trans Finset.subset_union_left)
  have view := h.framed inFrame
  have tail := suffix.framed inFrame
  have r := c.restored
  have saved : Bootstrap.Restored s y := ⟨(f 240 (by decide)).trans r.zero,(f 241 (by decide)).trans r.one,(f 242 (by decide)).trans r.two,
    (f 243 (by decide)).trans r.three,(f 244 (by decide)).trans r.spill⟩
  have val (slot value : ℕ) (mem : (slot,value) ∈ d.tables.bindings) := view.slots _ mem
  have slots : GroupCount.Slots s n d.stop (d.stop+xs.length) L d.storage.records fee dst d.stride y :=
    ⟨saved,tail.next,tail.total,val 14 _ (by simp [Heavy.Builder.Page.bindings]),
      (val 10 _ (by simp [Heavy.Builder.Page.bindings])).trans (congrArg Nat.cast d.leftCount),
      val 9 _ (by simp [Heavy.Builder.Page.bindings]),tail.rate,tail.incumbent,view.stride⟩
  obtain ⟨v,k,group,price,g,begins⟩ := GroupCount.begin_group xs slots rfl lower (by omega) tail.records
  have empty : ¬0 < t 153 := by simp [t]
  have pick := RawPath.no (r := (153 : Fin 256)) (a := NoPairs.leftArm) empty (flag.seq group)
  have body := cmp.seq (pick.seq (.skip _))
  have cleared : v 178=0 := (g 178 (by
    have a : 178 ∉ loadWrites GroupCount.openFields := by decide
    have b : 178 ∉ GroupCount.groupRegs := by decide
    simp [GroupCount.beginWrites,GroupCount.groupWrites,a,b,show ctl=256 by rfl]; omega)).trans (by simp [y])
  let back := (v.update ctl 1).update ctl 1
  have off : ¬0 < back 178 := by simp [back,Finsupp.update_apply,show ctl=256 by rfl,cleared]
  have run := RawPath.more (r := (178 : Fin 256)) (by change 0 < m 178; rw [c.live]; decide) body
    (RawPath.done (r := (178 : Fin 256)) (b := NoPairs.stepBody) off)
  have control : ctl ∈ scanWrites s ∪ GroupCount.beginWrites s := Finset.mem_union_left _ (includes s).2.2.2.2.2.2
  exact ⟨_,_,run.realize,by omega,(((inFrame.union_trans g).update control 1).update control 1).update control 1,
    begins_back (begins_back (begins_back begins lower) lower) lower⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
