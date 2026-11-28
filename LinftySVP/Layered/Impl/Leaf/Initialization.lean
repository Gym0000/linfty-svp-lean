import LinftySVP.Layered.Impl.Leaf.InverseRoot
import LinftySVP.Layered.Impl.Leaf.InverseBank
import LinftySVP.Layered.Impl.Leaf.SamplingSetup

/-! Run the exact inverse and sampler initializers on the same packet. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Initialization

open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
open InversePass (Workspace)
open InverseRoot (WorkspaceAt setup setupBound)
open Prime.Prepare.Bird (passMax outerRegs workSet)
open private copyRegs targetCells from LinftySVP.Layered.Impl.Prime.MatrixCopy
open private init latch init_path latch_path from LinftySVP.Layered.Impl.Leaf.InverseRoot

private theorem setup_packet {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {m : Memory}
    (p : PacketData w (Request.leaf d c : Request a .leaf).payload m)
    (fit : sized w a 5 (Request.leaf d c : Request a .leaf).payload)
    (size : m 27 = a.n) (src : m 110 = Wire.basis w a.n)
    (spill : m 25 = (w.ptr+(Request.leaf d c : Request a .leaf).payload.length+1 : ℕ))
    (word : (Request.leaf d c : Request a .leaf).widthOK) :
    let x := WorkspaceAt w (.leaf d c) fit
    ∃ u k, Steps w setup m u k ∧ k ≤ setupBound a.n d.gamma.basis ∧
      SameOutside (footprint w) m u ∧ InversePass.Entry x d.gamma.basis u ∧
      PacketData w (Request.leaf d c : Request a .leaf).payload u := by
  let q : Request a .leaf := .leaf d c
  let A := d.gamma.basis
  let x := WorkspaceAt w q fit
  have layout : x.output = x.spill+6+3*(a.n*a.n) := rfl
  have xSpill : x.spill = w.ptr+q.payload.length+1 := rfl
  have xSrc : x.source = Wire.basis w a.n := rfl
  have above := x.sourceLow
  have earlier := x.sourceEnd
  have later := x.outputEnd
  have hi := x.outputLow
  have room : 256 < w.hi := by omega
  have scratchHi : x.spill+6+3*(a.n*a.n) ≤ w.hi := by omega
  have fit' : stdWidth a ≤ w.width := fit.2
  obtain ⟨bounds,mag⟩ := InverseBounds.ready word fit'
  obtain ⟨v,i,scanned,ib,sf,D⟩ := InverseSource.path p size src fit' word
  have dimV := (sf 27 (by decide)).trans size
  have spillV := (sf 25 (by decide)).trans spill
  have spillLow : 257 < x.spill := by omega
  obtain ⟨ready,rf,two,outBase⟩ := init_path (p := x.spill) (n := a.n) dimV spillV spillLow scratchHi
  let s := evalBlock init v
  have keep (r : ℕ) (lo : 257 < r) : s r = m r := by
    have h := (rf r (by simp; omega))
    apply h.trans (sf r ?_)
    unfold InverseSource.writes
    have small : InverseSource.writes ⊆ Finset.range 258 := by decide
    exact fun h => by have := Finset.mem_range.mp (small h); omega
  have packet : readWordsAt s x.source (pairs (entries A)) := by
    intro i hi
    exact (keep _ (by omega)).trans ((Wire.fields p).basis i hi)
  have dim := (rf 27 (by decide)).trans dimV
  have D' := (rf 66 (by decide)).trans D
  have src' := (rf 110 (by decide)).trans ((sf 110 (by decide)).trans src)
  have spill' := (rf 25 (by decide)).trans spillV
  obtain ⟨t,filled,tf,mat⟩ := InverseCopy.path (p := x.spill) (src := x.source) (n := a.n) dim src' spill' D' packet above
    (by omega) scratchHi (bounds.den.trans (by have := bounds.limit; omega)) bounds.source
  have sub0 : InverseSource.writes ⊆ footprint w :=
    (by decide : InverseSource.writes ⊆ Finset.range 258).trans Finset.subset_union_left
  have sub1 : ({4,166,167} : Finset ℕ) ⊆ footprint w := (by decide : {4,166,167} ⊆ Finset.range 258).trans Finset.subset_union_left
  have vKeep (r : ℕ) (lo : r < 258) (no : r ∉ InverseCopy.bankWrites ∪ copyRegs) : t r = s r := by
    rw [Finset.mem_union,not_or] at no
    apply tf
    simp only [InverseCopy.writes,targetCells,cellRange,Finset.mem_union,Finset.mem_Ico,not_or]
    exact ⟨no.1,no.2,by omega,by omega⟩
  obtain ⟨z,j,det,jb,zf,hdet⟩ := SignedDet.path x.integer t (InverseCopy.table_length A)
    a.valid.1 bounds.unit mag bounds.envelope mat ((vKeep 4 (by decide) (by decide)).trans two)
  rw [InverseCopy.matrix] at hdet
  have zKeep (r : ℕ) (lo : r < 258) (safe : r ∉ outerRegs)
      (away : r ≠ 63 ∧ r ≠ 64) : z r = t r := by
    apply zf
    simp [SignedDet.writes,workSet,cellRange,safe,away.1,away.2,Workspace.integer,InverseCopy.layout]
    omega
  obtain ⟨last,lf,hout⟩ := latch_path hdet ((zKeep 5 (by decide) (by decide) (by decide)).trans mat.zero)
    (bounds.original.trans (by have := bounds.limit; omega)) room
  let u := evalBlock latch z
  have regs (r : ℕ) (low : r < 258) (n1 : r ∉ InverseCopy.bankWrites ∪ copyRegs)
      (n2 : r ∉ outerRegs) (n3 : r ≠ 63 ∧ r ≠ 64) (n4 : r ≠ 159) : u r = s r :=
    ((lf r (by simpa using n4)).trans (zKeep r low n2 n3)).trans (vKeep r low n1)
  have sub2 : InverseCopy.writes x.spill a.n ⊆ footprint w := by
    intro i hi
    simp only [InverseCopy.writes,targetCells,cellRange,Finset.mem_union,Finset.mem_Ico] at hi
    rcases hi with h|h|h|h
    · exact Finset.mem_union_left _ ((by decide : InverseCopy.bankWrites ⊆ Finset.range 258) h)
    · exact Finset.mem_union_left _ ((by decide : copyRegs ⊆ Finset.range 258) h)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  have sub3 : SignedDet.writes x.integer ⊆ footprint w := by
    intro i h
    simp only [SignedDet.writes,workSet,cellRange,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Ico,Workspace.integer,InverseCopy.layout] at h
    rcases h with (h|h|h)|h|h
    · exact Finset.mem_union_left _ ((by decide : outerRegs ⊆ Finset.range 258) h)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    · subst i; exact Finset.mem_union_left _ (by decide)
    · subst i; exact Finset.mem_union_left _ (by decide)
  have original : readWordsAt u x.source (pairs (entries A)) := by
    intro i hi
    have lim : (pairs (entries A)).length = 2*(a.n*a.n) := by simp [pairs_length,entries_length]
    have low : 257 < x.source+i := by omega
    have hi' : x.source+i < x.spill+6 := by omega
    have f0 := lf _ (by simp; omega : x.source+i ∉ ({159} : Finset ℕ))
    have f1 := zf _ (by
      simp [SignedDet.writes,workSet,cellRange,Workspace.integer,InverseCopy.layout,outerRegs,
        Prime.Prepare.Bird.rowRegs,Prime.Prepare.Bird.innerRegs]
      omega : x.source+i ∉ SignedDet.writes x.integer)
    have f2 := tf _ (by
      simp [InverseCopy.writes,InverseCopy.bankWrites,targetCells,copyRegs,cellRange]
      omega : x.source+i ∉ InverseCopy.writes x.spill a.n)
    exact (f0.trans (f1.trans f2)).trans (packet i hi)
  refine ⟨u,i+(7+((15+14*(a.n*a.n))+(j+1))),scanned.seq (ready.seq (filled.seq (det.seq last))),?_,?_,?_,?_⟩
  · unfold setupBound
    omega
  · exact ((((sf.mono sub0).trans (rf.mono sub1)).trans (tf.mono sub2)).trans (zf.mono sub3)).trans
      (lf.mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide))))
  · exact ⟨(regs 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dim,
      (regs 110 (by decide) (by decide) (by decide) (by decide) (by decide)).trans src',
      (regs 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans spill',
      (regs 66 (by decide) (by decide) (by decide) (by decide) (by decide)).trans D',
      hout,
      (regs 167 (by decide) (by decide) (by decide) (by decide) (by decide)).trans outBase,
      (regs 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans two,original⟩

  · apply Control.keep_packet p
    · have bankDisjoint (r : ℕ) (hr : r ∈ Control.bankABI) :
          r < 258 ∧ r ∉ InverseCopy.bankWrites ∪ copyRegs ∧ r ∉ outerRegs ∧
            (r ≠ 63 ∧ r ≠ 64) ∧ r ≠ 159 ∧
            r ∉ ({4,166,167} : Finset ℕ) ∧ r ∉ InverseSource.writes := by
        simp only [Control.bankABI,Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl|rfl|rfl <;> decide
      intro r hr
      obtain ⟨lo,hc,hd,ha,hl,hf,hw⟩ := bankDisjoint r hr
      exact ((regs r lo hc hd ha hl).trans (rf r hf)).trans (sf r hw)
    · intro r lo hi
      have rhi : r < x.spill := hi
      have rlo : 257 < r := w.above.trans_le lo
      have hz := zf r (by
        simp [SignedDet.writes,workSet,cellRange,Workspace.integer,InverseCopy.layout,outerRegs,
          Prime.Prepare.Bird.rowRegs,Prime.Prepare.Bird.innerRegs]
        omega : r ∉ SignedDet.writes x.integer)
      have ht := tf r (by
        simp [InverseCopy.writes,InverseCopy.bankWrites,targetCells,copyRegs,cellRange]
        omega : r ∉ InverseCopy.writes x.spill a.n)
      exact ((lf r (by simp; omega)).trans (hz.trans ht)).trans (keep r rlo)

/-- All inverse entries are produced by the original leaf program on its
represented packet, in one contiguous inverse cache. -/
theorem inverse {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {m : Memory}
    (p : PacketData w (Request.leaf d c : Request a .leaf).payload m)
    (fit : sized w a 5 (Request.leaf d c : Request a .leaf).payload)
    (word : (Request.leaf d c : Request a .leaf).widthOK) :
    let x := WorkspaceAt w (.leaf d c) fit
    ∃ u k, Steps w InverseRoot.code m u k ∧
      k ≤ 25+setupBound a.n d.gamma.basis+
        a.n*a.n*(InverseTable.cellBound a.n (InverseBounds.determinantBits a)+3) ∧
      SameOutside (footprint w) m u ∧
      (∀ i j : Fin a.n, Rational.Pair u (x.atIndex i j) (rationalInverse d.gamma.basis i j)) ∧
      PacketData w (Request.leaf d c : Request a .leaf).payload u := by
  let x := WorkspaceAt w (.leaf d c) fit
  obtain ⟨v,first,vf,entered⟩ := start_path p fit word
  have low := w.above
  have top := p.room
  rw [Wire.size] at top
  have endWire : Wire.node w a.n ≤ w.hi := by
    unfold Wire.node Wire.meshPtr Wire.scale Wire.basis
    omega
  obtain ⟨addressed,af,heads⟩ := Wire.addresses_path entered.packet.base entered.dimension endWire
  have wp := InputScalars.packet_keep entered.packet (af.mono (by decide))
  have wn := (af 27 (by decide)).trans entered.dimension
  have sp := (af 25 (by decide)).trans entered.spill
  obtain ⟨s,i,prepared,ib,sf,data,packet⟩ := setup_packet wp fit wn heads.basis sp word
  have budget := (InverseBounds.ready word fit.2).1
  obtain ⟨u,j,did,jb,keep,out,bank⟩ := InverseBank.table x data budget a.valid.1
  have ha : Wire.writes ⊆ footprint w :=
    (by decide : Wire.writes ⊆ Finset.range 258).trans Finset.subset_union_left
  have owns : InverseTable.writes x 0 ⊆ footprint w := by
    intro i h
    simp only [InverseTable.writes,cellRange,Finset.mem_union,Finset.mem_Ico] at h
    have base : x.spill = w.ptr+(Request.leaf d c : Request a .leaf).payload.length+1 := rfl
    have low := x.outputLow
    have top := x.outputEnd
    rcases h with h|h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  refine ⟨u,10+(10+(i+j)),first.seq (addressed.seq (prepared.seq did)),by omega,
    ((vf.trans (af.mono ha)).trans sf).trans (keep.mono owns),out,?_⟩
  apply Control.keep_packet packet bank
  intro r lo hi
  apply keep
  have rb := w.above
  have out := x.outputLow
  have endPacket : r < x.spill := hi
  simp [InverseTable.writes,cellRange,Finset.mem_Ico]
  omega

def bound {a : Input} (d : GridData a.n) :=
  (25+setupBound a.n d.gamma.basis+
      a.n*a.n*(InverseTable.cellBound a.n (InverseBounds.determinantBits a)+3)) +
    (112+Retry.stepBound a+9*treeDepth a.n+30*(2*InputScalars.bound a+1)+SamplingSetup.finishBound a d)

end LinftySVP.Layered.Main.Impl.Leaf.Initialization
