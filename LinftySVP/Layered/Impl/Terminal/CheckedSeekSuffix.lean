import LinftySVP.Layered.Impl.Terminal.GroupBeginChecked
import LinftySVP.Layered.Impl.Terminal.SeekEntry

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Directory Search.Terminal

variable {w : Window} {n L R : ℕ}
theorem checked_suffix {d : GroupView w n L R} {k fee dst : ℕ} {xs : List Radix.Record} {m : Memory}
    (h : Heap d m) (c : Cursor d d.lefts.length k m) (suffix : Remainder d fee dst xs m) {B : ℕ}
    (env : GroupCount.Priced.Limits w d.tables.spill n (d.stop+xs.length) L d.storage.records fee B)
    (values : GroupCount.Priced.Values w (d.stop+xs.length) B xs) (target : dst ≤ w.hi) :
    ∃ u t, Steps w (.whilePos 178 NoPairs.stepBody) m u t ∧ t ≤ 21*GroupCount.Priced.firstSize xs+91 ∧
      SameOutside (scanWrites d.tables.spill ∪ GroupCount.beginWrites d.tables.spill) m u ∧
      GroupCount.Begins d.tables.spill n d.stop L fee dst d.stride xs u := by
  let s := d.tables.spill
  have lower : 257 < s := d.tables.low
  have before : s+44 ≤ d.storage.records := d.tables.before
  let t := m.update 153 0
  have eq : m 151=m 140 := c.divide.trans c.row.symm
  have bound := positions d d.lefts.length 0 (le_rfl) (Nat.zero_le _)
  have width : addressBits d.divide ≤ (w.env 0).width := Merge.Rank.address_word w bound.2.2.2.1
  have val : m 151=(d.divide : ℤ) := c.divide
  have val' : m 140=(d.divide : ℤ) := c.row
  have room := env.spill; have reg : ctl < w.hi := by change 256 < w.hi; change s+44 ≤ w.hi at room; omega
  have cmp : Steps w (.atom (.sub 153 151 140)) m t 1 := by
    simpa [t,Named.Op.lower,bank,Op.eval,eq] using Steps.atom (w := w) (m := m) (.sub (153 : Fin 256) 151 140)
      (by intro r bad; cases bad) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,val,val',width]; change 256 < w.hi at reg; omega)
  let y := t.update 178 0
  have flag : Steps w (Machine.set 178 0) t y 1 := by
    simpa [y,Machine.set,Named.Op.lower,bank,Op.eval] using Steps.atom (w := w) (m := t) (.const (178 : Fin 256) 0)
      (by intro r bad; cases bad) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,show bits 0=0 by rfl]; change 256 < w.hi at reg; omega)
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
  obtain ⟨v,k,group,price,g,begins⟩ := GroupCount.Priced.begin_group xs slots rfl lower (by omega) tail.records env values target d.strideFit
  have empty : ¬0 < t 153 := by simp [t]
  have zero : t 153=0 := by simp [t]
  have pick := Steps.ifFalse (r := (153 : Fin 256)) (a := NoPairs.leftArm) empty reg (show bits (t 153) ≤ _ from zero ▸ Nat.zero_le _) (flag.seq group)
  have body := cmp.seq (pick.seq (Steps.skip w _))
  have cleared : v 178=0 := (g 178 (by
    have a : 178 ∉ loadWrites GroupCount.openFields := by decide
    have b : 178 ∉ GroupCount.groupRegs := by decide
    simp [GroupCount.beginWrites,GroupCount.groupWrites,a,b,show ctl=256 by rfl]; omega)).trans (by simp [y])
  let back := (v.update ctl 1).update ctl 1
  have off : ¬0 < back 178 := by simp [back,Finsupp.update_apply,show ctl=256 by rfl,cleared]
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by change 256 < w.hi at reg; omega : 1 ≤ w.hi)
  have zreg : back 178=0 := by simp [back,Finsupp.update_apply,show ctl=256 by rfl,cleared]
  have end_ := Steps.whileDone (r := (178 : Fin 256)) (body := NoPairs.stepBody) off reg (show bits (back 178) ≤ _ from zreg ▸ Nat.zero_le _)
  have run := Steps.whileMore (r := (178 : Fin 256)) (by change 0 < m 178; rw [c.live]; decide) reg
    (show bits (m 178) ≤ _ from c.live ▸ w1) body end_
  have control : ctl ∈ scanWrites s ∪ GroupCount.beginWrites s := Finset.mem_union_left _ (includes s).2.2.2.2.2.2
  exact ⟨_,_,run,by omega,(((inFrame.union_trans g).update control 1).update control 1).update control 1,
    begins_back (begins_back (begins_back begins lower) lower) lower⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
