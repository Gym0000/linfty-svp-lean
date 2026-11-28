import LinftySVP.Layered.Impl.Terminal.GroupWorkspace
import LinftySVP.Layered.Impl.Terminal.ModelScanOpening

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Seek.GroupView Heavy.Builder
set_option maxRecDepth 7000
open private Termination.bank_range from LinftySVP.Layered.Impl.Terminal.GroupBudgetFields
open private Directory.gateRegs from LinftySVP.Layered.Impl.Terminal.DirectoryOpening
open private ScanPacket.beginRegs from LinftySVP.Layered.Impl.Terminal.PortFrame
open private ScanPacket.buildBank from LinftySVP.Layered.Impl.Terminal.GroupWorkspace

theorem navigation_area (x : ScanPacket) (fit : x.Fits) :
    navWrites x.s ∪ GroupCount.beginWrites x.s ⊆ footprint x.w := by
  intro i mem
  by_contra outside
  have low := fit.pre; have slot := fit.spill_limit.1; have end_ := fit.parent
  have inc := fit.split; have recs := fit.spill_limit.2
  simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,not_or] at outside
  have nr : i ∉ navRegs ∧ i ∉ ScanPacket.beginRegs := by
    have h : navRegs ⊆ Finset.range 257 ∧ ScanPacket.beginRegs ⊆ Finset.range 257 := by decide
    exact ⟨fun e => by have := Finset.mem_range.mp (h.1 e); omega,fun e => by have := Finset.mem_range.mp (h.2 e); omega⟩
  have off : i ∉ mutableSlots x.s := by simp only [mutableSlots,Finset.mem_insert,Finset.mem_singleton]; omega
  have cells : i ∉ ({x.s+21,x.s+22,x.s+23,x.s+20,x.s+26,x.s+27,x.s+4}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have r := Finset.notMem_union.mp nr.2
  exact (Finset.notMem_union.mpr ⟨Finset.notMem_union.mpr ⟨nr.1,off⟩,Finset.notMem_union.mpr ⟨r.1,Finset.notMem_union.mpr ⟨r.2,cells⟩⟩⟩) mem

theorem directory_area (x : ScanPacket) (fit : x.Fits) :
    reportChanges x.s x.a.n x.left.length x.right.length ⊆ footprint x.w := by
  intro i mem
  by_contra outside
  simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,not_or] at outside
  have nr : i ∉ executionBank := fun e => by have := Finset.mem_range.mp (Termination.bank_range.1 e); omega
  have st := fit.pre; have start := (Occurrences.bounds x fit).start; have co := (Occurrences.bounds x fit).cofactorEnd
  have c := fit.copy; have masks := fit.masks; have counts := fit.counts
  have mats := (buffer_bounds x.s x.a.n x.left.length x.right.length).2.2.2
  change x.areas.masks+x.total ≤ x.areas.matrices at mats
  have cof : CofactorPass.base x.areas.matrices x.a.n=x.areas.cofactors := by unfold CofactorPass.base areas Layout.areas; dsimp; omega
  change i ∈ (Directory.gateRegs ∪ (labelWrites x.s x.areas.matrices x.a.n ∪
    (recordWrites x.areas.records x.areas.masks x.total ∪ Sort.changed x.s x.areas.records x.areas.sortTemp x.total))) ∪ {3,25,ctl} at mem
  simp only [executionBank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or] at nr
  simp only [labelWrites,recordWrites,labelArea,Sort.changed,Sort.buffers,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,cof] at mem
  rcases nr with ⟨⟨gate,⟨label,head,h140,control,occs⟩,sort,scan⟩,three,tag,addr,last⟩
  have mat : x.areas.matrices ≤ x.areas.cofactors := Nat.le_add_right ..
  simp only [gate,label,head,h140,control,occs,sort,scan,three,tag,addr,last,false_or,or_false] at mem
  omega

theorem build_area {x : ScanPacket} {d : Catalog x} {g : View x} (fit : x.Fits) (attached : Attached d g) :
    lightRegs ∪ buildWrites g.tables ⊆ footprint x.w := by
  intro i mem
  by_contra outside
  simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,not_or] at outside
  have nr : i ∉ ScanPacket.buildBank := fun e => by have := Finset.mem_range.mp ((by decide : ScanPacket.buildBank ⊆ Finset.range 257) e); omega
  have rn := g.rightUnique.length_le_card; rw [Fintype.card_fin] at rn
  have p : x.w.ptr < g.tables.spill := attached.spill.symm ▸ fit.pre
  have st := g.tables.before; have bounds := g.bounds
  have record := bounds.records; have mask := bounds.masks; have cnt := bounds.count
  have off := g.storage.offsetEnd; have ids := g.tables.idSpace; have banks := g.tables.linkEnd; rw [g.dimension] at banks
  have start : 2^x.a.n ≤ (x.a.n+1)*2^x.a.n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have tail : g.tables.links+3*(1*2^x.a.n) ≤ x.w.hi := by omega
  simp only [ScanPacket.buildBank,Finset.mem_union,not_or] at nr
  simp only [buildWrites,histogramWrites,scatterArea,leafWrites,Heavy.layerWrites,Heavy.countBase,Heavy.linkBase,arena,Heavy.Arena.pitch,
    Finset.mem_union,Finset.mem_Ico] at mem
  rcases nr with ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩
  simp only [a,b,c,d,e,f,false_or,or_false,Nat.one_mul] at mem
  omega

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
