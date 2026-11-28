import LinftySVP.Layered.Impl.Terminal.RecordLabels
import LinftySVP.Layered.Impl.Terminal.PreparedCost

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Model Kit Termination
set_option maxRecDepth 6500

theorem label_reg_bound : labelRegs ⊆ Finset.range 257 := by decide
theorem record_reg_bound : headRegs ∪ insert 140 (insert ctl occurrenceBank) ⊆ Finset.range 257 := by decide

theorem buffer_bounds (s n l r : ℕ) :
    let a := Layout.areas s n l r
    s+44 ≤ a.records ∧ a.records+2*(l+r)=a.sortTemp ∧ a.sortTemp+2*(l+r)=a.masks ∧
      a.masks+(l+r) ≤ a.matrices := by
  dsimp only [Layout.areas,Machine.fixedSlots]
  generalize 2^n=pitch
  omega

theorem label_inputs {a : Input} {w : Window} {d : GridData a.n} {z xs ys b m v}
    (pg : Page a w d z xs ys b m) :
    let s := Frame.spill (.terminal (a := a) d z xs ys b) w
    let layout := Layout.areas s a.n xs.length ys.length
    Bootstrap.Restored s m → SameOutside (labelWrites s layout.matrices a.n) m v →
      LabelInput s a.n d.gamma.p layout.records layout.masks (xs.length+ys.length) v ∧
      v 240=0 ∧ v (s+31)=(layout.sortTemp : ℤ) := by
  intro s layout R f
  have above := w.above
  have low : 257<s := by dsimp [s,Frame.spill]; omega
  obtain ⟨first,second,third,last⟩ := buffer_bounds s a.n xs.length ys.length
  change s+44 ≤ layout.records at first
  change layout.records+2*(xs.length+ys.length)=layout.sortTemp at second
  change layout.sortTemp+2*(xs.length+ys.length)=layout.masks at third
  change layout.masks+(xs.length+ys.length) ≤ layout.matrices at last
  have bank (i : ℕ) (hi : i ≤ 256) (clean : i ∉ labelRegs) := f i (by
    simp [labelWrites,clean,Finset.mem_Ico]; omega)
  have slot (k : ℕ) (hk : k<40) := f (s+k) (by
    have ne : s+k ∉ labelRegs := fun h => by have := Finset.mem_range.mp (label_reg_bound h); omega
    simp [labelWrites,ne,Finset.mem_Ico]; omega)
  exact ⟨⟨(bank 244 (by decide) (by decide)).trans R.spill,(bank 241 (by decide) (by decide)).trans R.one,
    (bank 242 (by decide) (by decide)).trans R.two,(slot 37 (by decide)).trans (pg.wire ⟨(37,40),_⟩ (by simp [Layout.wireBindings])),
    (slot 33 (by decide)).trans (pg.wire ⟨(33,154),_⟩ (by simp [Layout.wireBindings])),
    (slot 14 (by decide)).trans (pg.arena ⟨(14,169),_⟩ (by simp [Layout.areaBindings,layout,s])),
    (slot 15 (by decide)).trans (pg.arena ⟨(15,172),_⟩ (by simp [Layout.areaBindings,layout,s])),
    (slot 30 (by decide)).trans (pg.wire ⟨(30,165),_⟩ (by simp [Layout.wireBindings]))⟩,
    (bank 240 (by decide) (by decide)).trans R.zero,(slot 31 (by decide)).trans (pg.arena ⟨(31,171),_⟩ (by simp [Layout.areaBindings,layout,s]))⟩

theorem record_preserved {m v : Memory} {s src mask n p T}
    (h : LabelInput s n p src mask T m) (low : 257 < s) (room : s+44 ≤ src) (sep : src+2*T ≤ mask)
    (f : SameOutside (recordWrites src mask T) m v) :
    LabelInput s n p src mask T v ∧ v 240=m 240 ∧ v (s+31)=m (s+31) := by
  let regs := headRegs ∪ insert 140 (insert ctl occurrenceBank)
  have before (i : ℕ) (nr : i ∉ regs) (small : i<src) : v i=m i := by
    apply f
    simp only [regs,Finset.mem_union,Finset.mem_insert,not_or] at nr
    simp [recordWrites,labelArea,nr.1,nr.2.1,nr.2.2.1,nr.2.2.2,Finset.mem_Ico]; omega
  have slot (k : ℕ) (safe : k<44) := before (s+k) (fun e => by have := Finset.mem_range.mp (record_reg_bound e); omega) (by omega)
  exact ⟨⟨(before 244 (by decide) (by omega)).trans h.spill,(before 241 (by decide) (by omega)).trans h.one,
    (before 242 (by decide) (by omega)).trans h.two,(slot 37 (by decide)).trans h.dim,(slot 33 (by decide)).trans h.modulus,
    (slot 14 (by decide)).trans h.source,(slot 15 (by decide)).trans h.masks,(slot 30 (by decide)).trans h.count⟩,
    before 240 (by decide) (by omega),slot 31 (by decide)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory
