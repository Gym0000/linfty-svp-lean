import LinftySVP.Layered.Impl.Leaf.StartFull
import LinftySVP.Layered.Impl.Leaf.MeasuredCount

/-! The joint initialization with its measured bound. The result is the
same saved inverse and scalar workspace used by the leaf loop. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.MeasuredStart

open Algorithm Structured Model Kit ReduceBasis Workspace
open StartFull (scalarCode code Ready)
open private StartFull.range_subset StartFull.scalar_registers StartFull.prep_registers StartFull.end_registers
  from LinftySVP.Layered.Impl.Leaf.StartFull
open private SamplingSetup.stashAttempts SamplingSetup.stash_path
  from LinftySVP.Layered.Impl.Leaf.SamplingSetup
open private retries_fit from LinftySVP.Layered.Impl.Prime.Original

def scalarFuel {a : Input} (d : GridData a.n) :=
  12+Retry.stepBound a+Page.cost a.n+MeasuredScalars.fuel a+MeasuredCount.fuel a d

def fuel {a : Input} (d : GridData a.n) := MeasuredInverse.fuel a d+scalarFuel d+38

private theorem scalar_path {r a w d c m} (x : View a w d c) (input : PacketData w x.req.payload m)
    (node : NodeAt r a d 0 c) (word : x.req.widthOK) :
    ∃ u k, Steps w scalarCode m u k ∧
      k ≤ scalarFuel d ∧
      SameOutside (footprint w) m u ∧ SamplingSetup.Config a w d c u ∧
      SamplerCache.Widths a d ∧ u 207 = x.child.ptr ∧ u 208 = Lcap a.n := by
  have fit := x.fits
  have top := fit.2
  have bank : ctl < w.hi := by change 256 < w.hi; have := input.room; have := w.above; omega
  have low : 257 < x.spill := by unfold View.spill; have := w.above; omega
  have page := x.spill_room
  obtain ⟨v,start,vf,enter⟩ := start_path input fit word
  obtain ⟨z,i,retry,ib,zf,tries,intensity,size,height⟩ := RetryData.path enter.packet enter.dimension top
  obtain ⟨save,sf,tries'⟩ := SamplingSetup.stash_path bank tries (retries_fit a w top)
  let t := evalBlock SamplingSetup.stashAttempts z
  have frm := zf.union_trans sf
  have p := InputScalars.packet_keep enter.packet (frm.mono (by decide))
  have dim := (frm 27 (by decide)).trans enter.dimension
  have ni := (sf 74 (by decide)).trans intensity
  have Sz := (sf 172 (by decide)).trans size
  have h := (sf 8 (by decide)).trans height
  obtain ⟨s,j,addresses,jb,af,child,cap⟩ := Page.path (w := w) (b := x.spill) dim Sz h ni p.brkReg p.brk low (by omega)
  have suited : PacketData w x.req.payload s := InputScalars.packet_keep p (af.mono (by decide))
  have cnt := (af 9 (by decide)).trans ((frm 9 (by decide)).trans enter.count)
  obtain ⟨y,k,scalars,kb,yf,actual,N',r'⟩ := MeasuredScalars.path node fit suited
    ((af 27 (by decide)).trans dim) cnt word
  have ⟨_,mod,rad,half,radius,coin⟩ := Budgets.proposal_inputs actual node
  have sw : SamplerCache.Widths a d := ⟨mod,rad,half,radius,coin,
    Budgets.widen (InputScalars.delta_words word) (Budgets.payload_le a)⟩
  obtain ⟨u,l,tail,lb,uf,cfg⟩ := MeasuredCount.path actual node
    (N'.trans ((af 74 (by decide)).trans ni)) (r'.trans ((af 155 (by decide)).trans tries')) top
  have first : SameOutside (footprint w) m t :=
    vf.trans (frm.mono (StartFull.range_subset (w := w) (by decide)))
  have c₁ := Control.registers_keep StartFull.prep_registers scalars (i := 207) (by decide) (by decide)
  have c₂ := Control.registers_keep StartFull.end_registers tail (i := 207) (by decide) (by decide)
  have d₁ := Control.registers_keep StartFull.prep_registers scalars (i := 208) (by decide) (by decide)
  have d₂ := Control.registers_keep StartFull.end_registers tail (i := 208) (by decide) (by decide)
  refine ⟨u,10+(i+(2+(j+(k+l)))),start.seq (retry.seq (save.seq (addresses.seq (scalars.seq tail)))),?_,
    (((first.trans (af.mono (StartFull.range_subset (w := w) (by decide)))).trans yf).trans uf),cfg,sw,?_,(d₂.trans d₁).trans cap⟩
  · unfold scalarFuel; omega
  · rw [x.child_def]
    exact (c₂.trans c₁).trans child

theorem path {r a w d c m} (x : View a w d c) (input : PacketData w x.req.payload m)
    (node : NodeAt r a d 0 c) (spec : ReductionSpec r) (word : x.req.widthOK) :
    ∃ u k, Steps w StartFull.code m u k ∧ k ≤ fuel d ∧ SameOutside (footprint w) m u ∧
      Ready x u ∧ SamplerCache.Widths a d ∧ u 4 = (⌈proposals d⌉₊ : ℤ) ∧ u 9 = 0 := by
  obtain ⟨z,i,inverse,ib,zf,inv,packet⟩ := MeasuredInverse.path node spec input x.fits word
  obtain ⟨t,j,scalars,jb,tf,cfg,width,child,cap⟩ := scalar_path x packet node word
  obtain ⟨s,addresses,sf,geom,ret⟩ := Workspace.path x cfg.packet cfg.dim
  have keep (r : ℕ) (hr : r ∉ Workspace.writes) := sf r hr
  have moved : SamplingSetup.Config a w d c s :=
    ⟨InputScalars.packet_keep cfg.packet (sf.mono (by
      unfold Workspace.writes InputScalars.scratch
      decide)),(keep 27 (by decide)).trans cfg.dim,(keep 9 (by decide)).trans cfg.empty,
      (keep 4 (by decide)).trans cfg.left,
      ⟨(keep 30 (by decide)).trans cfg.draw.modulus,(keep 31 (by decide)).trans cfg.draw.width,
        (keep 32 (by decide)).trans cfg.draw.attempts⟩,
      VectorScan.keep sf (by decide) (by decide) cfg.retention,(keep 158 (by decide)).trans cfg.retentionWidth,
      (keep 47 (by decide)).trans cfg.center,(keep 46 (by decide)).trans cfg.radix,
      VectorScan.keep sf (by decide) (by decide) cfg.radius,VectorScan.keep sf (by decide) (by decide) cfg.delta⟩
  obtain ⟨u,save,uf,bank⟩ := SamplerCache.save_path moved node width x.fits.2
  have sf' : Workspace.writes ⊆ Finset.range 258 := by decide
  have uf' : SamplerCache.saveWrites ⊆ Finset.range 258 := by decide
  have after := (sf.mono (StartFull.range_subset (w := w) sf')).trans (uf.mono (StartFull.range_subset (w := w) uf'))
  have same (r : ℕ) (hi : 257 < r) : u r = z r := by
    have e : ctl ≠ r := by change 256 ≠ r; omega
    exact (uf r (fun h => by have := Finset.mem_range.mp (uf' h); omega)).trans
      ((sf r (fun h => by have := Finset.mem_range.mp (sf' h); omega)).trans
        (Control.registers_keep StartFull.scalar_registers scalars (by change 256 < r; omega) e))
  have table := GeometryLayout.inverse_rows x.fits inv
  have ix := x.geom.inverseEnd
  have px := x.geom.proposalEnd
  have cx := x.geom.centerEnd
  have bx := x.geom.basisEnd
  have bl := x.geom.basisLow
  have finalInv (i j : Fin a.n) :
      Rational.Pair u ((GeometryLayout.matrixRow x.geom.inverse i).atIndex j.val)
        (rationalInverse d.gamma.basis i j) := by
    have h := (Finset.mem_Ico.mp (GeometryLayout.row_cell (p := x.geom.inverse) i j).1).1
    exact ⟨(same _ (by omega)).trans (table i j).num,(same _ (by omega)).trans (table i j).den⟩
  have lastPacket := Control.keep_packet moved.packet
    (by
      intro r h
      exact uf r (fun e => Finset.disjoint_left.mp (by decide) h e))
    (by intro r lo hi; exact uf r (fun h => by have := Finset.mem_range.mp (uf' h); have := w.above; omega))
  exact ⟨u,i+(j+(25+13)),inverse.seq (scalars.seq (addresses.seq save)),by
    unfold fuel; omega,
    (zf.trans tf).trans after,
    ⟨lastPacket,geom.keep uf (by decide),finalInv,bank,
      (uf 207 (by decide)).trans ((sf 207 (by decide)).trans child),
      (uf 208 (by decide)).trans ((sf 208 (by decide)).trans cap),(uf 209 (by decide)).trans ret⟩,
    width,(uf 4 (by decide)).trans moved.left,(uf 9 (by decide)).trans moved.empty⟩

end LinftySVP.Layered.Main.Impl.Leaf.MeasuredStart
