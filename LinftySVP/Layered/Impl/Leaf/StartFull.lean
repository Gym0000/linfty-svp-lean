import LinftySVP.Layered.Impl.Leaf.Initialization
import LinftySVP.Layered.Impl.Leaf.Workspace
import LinftySVP.Layered.Impl.Leaf.Page
import LinftySVP.Layered.Impl.Leaf.SamplerCache

/-! The leaf loop uses a single initialized workspace with the original wire
packet, the exact inverse, sampler parameters, and the list arena. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.StartFull

open Algorithm Structured Model Kit ReduceBasis Workspace
open private SamplingSetup.stashAttempts SamplingSetup.stash_path
  from LinftySVP.Layered.Impl.Leaf.SamplingSetup
open private retries_fit from LinftySVP.Layered.Impl.Prime.Original

def scalarCode : Text := .seq leafStart (.seq Retry.code (.seq (block SamplingSetup.stashAttempts)
  (.seq Page.code (.seq InputScalars.prepare SamplingSetup.fromScalars))))

def code : Text := .seq InverseRoot.code (.seq scalarCode (.seq Workspace.code SamplerCache.save))

def bound {a : Input} (d : GridData a.n) := Initialization.bound d + Page.cost a.n + 38

structure Ready {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    (x : View a w d c) (m : Memory) : Prop where
  packet : PacketData w x.req.payload m
  geometry : GeometryLayout.Params x.geom m
  inverse : ∀ i : Fin a.n, (GeometryLayout.matrixRow x.geom.inverse i).stores m (rationalInverse d.gamma.basis i)
  cache : SamplerCache.InBank a d m
  child : m 207 = x.child.ptr
  cap : m 208 = Lcap a.n
  retained : m 209 = x.retained

private theorem range_subset {w : Window} {S : Finset ℕ} (h : S ⊆ Finset.range 258) :
    S ⊆ footprint w := h.trans Finset.subset_union_left

private theorem scalar_registers : Control.RegisterText ctl (lowered scalarCode) := by decide

private theorem prep_registers : Control.RegisterText 192 (lowered InputScalars.prepare) := by decide
private theorem end_registers : Control.RegisterText 192 (lowered SamplingSetup.fromScalars) := by decide

private theorem scalar_path {r a w d c m} (x : View a w d c) (input : PacketData w x.req.payload m)
    (node : NodeAt r a d 0 c) (word : x.req.widthOK) :
    ∃ u k, Steps w scalarCode m u k ∧
      k ≤ 112+Retry.stepBound a+9*treeDepth a.n+30*(2*InputScalars.bound a+1)+
        SamplingSetup.finishBound a d+Page.cost a.n ∧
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
  obtain ⟨y,k,scalars,kb,yf,actual,N',r'⟩ := InputScalars.prepare_path node fit suited
    ((af 27 (by decide)).trans dim) cnt word
  have ⟨_,mod,rad,half,radius,coin⟩ := Budgets.proposal_inputs actual node
  have sw : SamplerCache.Widths a d := ⟨mod,rad,half,radius,coin,
    Budgets.widen (InputScalars.delta_words word) (Budgets.payload_le a)⟩
  obtain ⟨u,l,tail,lb,uf,cfg⟩ := SamplingSetup.from_scalars_path actual node
    (N'.trans ((af 74 (by decide)).trans ni)) (r'.trans ((af 155 (by decide)).trans tries')) top
  have first : SameOutside (footprint w) m t :=
    vf.trans (frm.mono (range_subset (w := w) (by decide)))
  have c₁ := Control.registers_keep prep_registers scalars (i := 207) (by decide) (by decide)
  have c₂ := Control.registers_keep end_registers tail (i := 207) (by decide) (by decide)
  have d₁ := Control.registers_keep prep_registers scalars (i := 208) (by decide) (by decide)
  have d₂ := Control.registers_keep end_registers tail (i := 208) (by decide) (by decide)
  refine ⟨u,10+(i+(2+(j+(k+l)))),start.seq (retry.seq (save.seq (addresses.seq (scalars.seq tail)))),?_,
    (((first.trans (af.mono (range_subset (w := w) (by decide)))).trans yf).trans uf),cfg,sw,?_,(d₂.trans d₁).trans cap⟩
  · omega
  · rw [x.child_def]
    exact (c₂.trans c₁).trans child

theorem path {r a w d c m} (x : View a w d c) (input : PacketData w x.req.payload m)
    (node : NodeAt r a d 0 c) (word : x.req.widthOK) :
    ∃ u k, Steps w code m u k ∧ k ≤ bound d ∧ SameOutside (footprint w) m u ∧
      Ready x u ∧ SamplerCache.Widths a d ∧ u 4 = (⌈proposals d⌉₊ : ℤ) ∧ u 9 = 0 := by
  obtain ⟨z,i,inverse,ib,zf,inv,packet⟩ := Initialization.inverse input x.fits word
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
  have after := (sf.mono (range_subset (w := w) sf')).trans (uf.mono (range_subset (w := w) uf'))
  have same (r : ℕ) (hi : 257 < r) : u r = z r := by
    have e : ctl ≠ r := by change 256 ≠ r; omega
    exact (uf r (fun h => by have := Finset.mem_range.mp (uf' h); omega)).trans
      ((sf r (fun h => by have := Finset.mem_range.mp (sf' h); omega)).trans
        (Control.registers_keep scalar_registers scalars (by change 256 < r; omega) e))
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
    unfold bound Initialization.bound; omega,
    (zf.trans tf).trans after,
    ⟨lastPacket,geom.keep uf (by decide),finalInv,bank,
      (uf 207 (by decide)).trans ((sf 207 (by decide)).trans child),
      (uf 208 (by decide)).trans ((sf 208 (by decide)).trans cap),(uf 209 (by decide)).trans ret⟩,
    width,(uf 4 (by decide)).trans moved.left,(uf 9 (by decide)).trans moved.empty⟩

end LinftySVP.Layered.Main.Impl.Leaf.StartFull
