import LinftySVP.Layered.Impl.ReduceBasis.TopFillShortSlices
import LinftySVP.Layered.Impl.ReduceBasis.TopFillShortFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Slice Known reg field basis)

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· top_callee_reads); (· intro i h; top_callee_bounds)))
/-- One public execution of all four shortCall phases, retaining the parent
frame and placing the selected coefficients at the parent's compact vector. -/
theorem fillShortFrameP (w : Window) {m d} (B : Mat m d) (fp cp src rp dst top : ℕ) (b : Budget)
    (code : Text) (hd : 64 ≤ d) (hf : 257<fp) (space : fp+96 ≤ cp)
    (source : fp+96 ≤ src) (sourceEnd : src+2*(m*d) ≤ cp) (dest : fp+96 ≤ dst) (destEnd : dst+d ≤ cp)
    (ad : SlideOracleV2.Admissible B) (lim : Gram.limit cp m d ≤ w.hi)
    (cap : (childAddrs cp m d (SlidePort.Entry.shortVia.slots (shortArgs B))).scratch+
      ((m+m+1)*d)+m+d+SlidePort.Entry.shortVia.slots (shortArgs B)+1 ≤ w.hi)
    (hist : SlidePort.Entry.shortVia.slots (shortArgs B)+2*d+5<w.hi)
    (wd : Kern.Widths m (SlideGramSize.gramWidth B) (w.env 0).width)
    (vw : 2*SlideVolume.volumeWidth B+1 ≤ (w.env 0).width)
    (wide : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width)
    (vector : ∀ i, bits ((selectCoeff B).out i) ≤ (w.env 0).width)
    (topFit : top ≤ w.hi) (fits : b.fits w)
    (child : SlideOracleV2.ShortPath code cp (shortArgs B) (selectCoeff B) top b) :
    PRule w (shortCall (MV.ChildText.short code)) (selectArea fp cp rp dst d w.hi)
      (selectInputs B fp cp src rp dst) [reg 3 fp,SlideMemory.coeff dst (selectCoeff B).out]
      ((selectCoeff B).work+fillShortExtra B) := by
  have cap' := cap
  dsimp only [childAddrs] at cap'
  have buf : SlideMemory.Buffer fp cp src (2*(m*d)) := ⟨⟨by omega,Or.inr source⟩,sourceEnd⟩
  have layout := fillChildLayoutP w B fp cp src _ (by omega) hf space source sourceEnd cap wide
  rw [canonicalAddrs cp (shortArgs B) .shortVia (max_eq_left (C5.block_range hd).2.2)] at layout
  have outputRoom : cp+96 ≤ SlidePort.outputBase cp m d ∧ SlidePort.outputBase cp m d+d ≤ w.hi ∧ SlidePort.outputBase cp m d<w.hi := by
    dsimp only [SlidePort.outputBase,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,
      SlideCalls.frameWords]
    omega
  have copy : PRule w (SlideCopy.fromSlots 18 29 20) (SlideCopy.area dst d ∪ {155,161,164,166})
      [reg 3 fp,field fp 18 d,field fp 29 (SlidePort.outputBase cp m d),field fp 20 dst,
        SlideMemory.coeff (SlidePort.outputBase cp m d) (selectCoeff B).out]
      [SlideMemory.coeff dst (selectCoeff B).out] (9+(2+(d*(4+6)+3))) :=
    fromSlotsP w (selectCoeff B).out fp 18 29 20 (SlidePort.outputBase cp m d) dst (by omega) hf
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) outputRoom.2.1 (by omega) vector
  apply beginP
  refine PFrag.fee (f := fillHistoryFee B+(childLayoutFee m d+
    ((96+((selectCoeff B).work+1))+((9+(2+(d*(4+6)+3)))+0)))) ?_ (by unfold fillShortExtra; omega)
  stp advanceP (fillHistoryP w B fp cp src hf space buf hd ad lim hist wd vw wide)
  stp advanceP layout
  stp advanceP (fillShortSlicesP w B fp cp top b code hd hf space cap fits child)
  apply advanceP copy
  · top_callee_reads
  · intro i h; simp only [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Ico] at h; top_callee_bounds
  exact finishP (by
    slide_read_sources
    apply (SlideMemory.park_scalar ..).mpr
    simp only [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]
    omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
