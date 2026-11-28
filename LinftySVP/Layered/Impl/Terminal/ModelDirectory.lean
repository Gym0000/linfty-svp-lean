import LinftySVP.Layered.Impl.Terminal.RecordSemantics
import LinftySVP.Layered.Impl.Terminal.OriginalOrder
import LinftySVP.Layered.Impl.Terminal.DirectoryHalts
import LinftySVP.Layered.Impl.Terminal.FuelPath

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination Search.Terminal
open private Directory.pairs_ofFn from LinftySVP.Layered.Impl.Terminal.DirectoryHalts

structure ToSort (x : ScanPacket) (m : Memory) : Prop where
  header : LabelInput x.s x.a.n x.grid.gamma.p x.areas.records x.areas.masks x.total m
  other : m (x.s+31)=x.areas.sortTemp
  zero : m 240=0
  pairs : Sort.Pairs m x.areas.records (expected x)
  masks : ∀ i : Fin x.total, m (x.areas.masks+i.val)=(mask x i : ℤ)

theorem arithmetic_and_records (x : ScanPacket) {r : Reduction} {m : Memory}
    (dom : x.req.domain r) (width : x.req.widthOK) (size : sized x.w x.a 8 x.req.payload)
    (page : Page x.a x.w x.grid x.center x.left x.right x.original m) (rest : Bootstrap.Restored x.s m) :
    ∃ u k, Steps x.w (.seq Machine.prepareLabels Machine.labelRecords) m u k ∧
      k ≤ inputFuel x.a+labelFuel x.a.n x.total ∧
      SameOutside (labelWrites x.s x.areas.matrices x.a.n ∪ recordWrites x.areas.records x.areas.masks x.total) m u ∧ ToSort x u := by
  have fit := x.fits dom size
  have bounds := Occurrences.widths x width
  have price := bounds.prime.trans ((payload_fits_word _).trans (size.2.trans (show x.w.width ≤ (x.w.env 0).width by simp [Window.env]; omega)))
  obtain ⟨j,v,k₁,prep,b₁,f,coeffs⟩ := prepare_path page dom size price rest
  have dir := prepared x fit page rest f coeffs
  have digits := (Label.terminal_pivot dom.1).2.1
  obtain ⟨u,k₂,rows,b₂,g,read⟩ := labels_checked x j dir fit size.2 bounds coeffs.pivot (digits j)
  obtain ⟨init,null_,back⟩ := label_inputs page rest f
  have room := Occurrences.bounds x fit
  obtain ⟨hdr,zero,copy⟩ := record_preserved init fit.low room.start room.records g
  have budget := prep_fuel_input dom.1
  refine ⟨u,_,prep.seq rows,by omega,f.union_trans g,⟨hdr,copy.trans back,zero.trans null_,?_,fun i => (read i i.isLt).2.2⟩⟩
  exact Directory.pairs_ofFn x.total _ _ (fun i => ⟨(read i i.isLt).1,(read i i.isLt).2.1⟩)

structure Ordered (x : ScanPacket) (src dst : ℕ) (m : Memory) : Prop where
  buffers : Sort.Sides x.areas.records x.areas.sortTemp src dst
  source : m (x.s+14)=src
  other : m (x.s+31)=dst
  records : Sort.Pairs m src (Radix.rounds x.grid.gamma.p.size (expected x))
  masks : ∀ i : Fin x.total, m (x.areas.masks+i.val)=(mask x i : ℤ)

theorem sorted_masks {x : ScanPacket} {m v : Memory} (fit : x.Fits) (pre : ToSort x m)
    (f : SameOutside (Sort.changed x.s x.areas.records x.areas.sortTemp x.total) m v) :
    ∀ i : Fin x.total, v (x.areas.masks+i.val)=(mask x i : ℤ) := by
  intro i
  have low := fit.low; have root := (bounds x fit).start; have cut := fit.copy; have end_ := fit.masks
  have large : 257 < x.areas.masks+i.val := by omega
  have bank : x.areas.masks+i.val ∉ Sort.headerRegs ∪ Sort.roundRegs := fun h => by
    have := Finset.mem_range.mp ((by decide : Sort.headerRegs ∪ Sort.roundRegs ⊆ Finset.range 257) h); omega
  apply (f _ ?_).trans (pre.masks i)
  simp only [Sort.changed,Sort.buffers,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,not_or] at bank ⊢
  exact ⟨⟨bank.1,bank.2,by omega,by omega⟩,by omega,by omega,by omega⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
