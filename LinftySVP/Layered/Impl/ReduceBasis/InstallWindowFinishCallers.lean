import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishEmbedFrame
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishContext
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCollect

/-! Install frame wrappers for the LLL and tidy array kernels. Copies use
the original frame slots and the ledger update uses the returned counters. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (reg field basis change lllArea)

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_lll_reads); (· intro i h; slide_lll_bounds)))
theorem lllFrameP (w : Window) {m d} (B : Mat m d) (fp p src dst old pk : ℕ)
    (hf : 257 < fp) (srcLo : fp+96 ≤ src) (dstLo : fp+96 ≤ dst)
    (srcEnd : src+2*(m*d) ≤ p) (dstEnd : dst+2*(d*d) ≤ p) (lim : LLL.limit p m d < w.hi)
    (mh : m < w.hi) (dh : d < w.hi) (inner : TailRegs w p B)
    (input : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width)
    (output : ∀ i, bits (SlideWire.word (SlideWire.changeGrid (C5.lll B).out) i) ≤ (w.env 0).width)
    (bill : (old+(C5.lll B).localOps).size ≤ (w.env 0).width)
    (peak : (max pk (C5.lll B).peak).size ≤ (w.env 0).width) :
    let r := C5.lll B
    ∃ fee, Top.PRule w (SlideMatrices.lll 0 18 22 23) (lllArea fp p m d dst)
      [reg 3 fp,field fp 0 m,field fp 18 d,field fp 22 src,field fp 23 dst,field fp 11 p,
        field fp 12 old,field fp 13 pk,basis src B]
      [change dst r.out,field fp 12 (old+r.localOps),field fp 13 (max pk r.peak)] fee := by
  intro r
  let up := LLL.uBase p m d
  obtain ⟨be,re,ue⟩ := SlideMemory.numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=up at re
  change up+2*(d*d) ≤ LLL.limit p m d at ue
  have first := finishCopyP w B fp 0 18 22 11 src p hf (by decide) (by decide) (by decide) (by decide)
    srcLo (by omega) (by omega) (by omega) (Or.inr srcEnd) mh dh input
  have last := finishCopyP w (SlideWire.changeGrid r.out) fp 18 18 42 23 up dst hf
    (by decide) (by decide) (by decide) (by decide) (by omega) dstLo (by omega) (by omega)
    (Or.inl (by omega)) dh dh output
  eapply Exists.intro
  apply Top.beginP
  adv first
  adv (basicLoadsP w fp 0 18 11 m d p hf (by omega) (by omega) (by omega) mh dh (by omega))
  adv inner
  adv (Top.storeP w fp 42 up 194 (by decide) hf (by omega) (by omega))
  adv (ShortPage.collectP w fp old pk r.localOps r.peak hf (by omega) bill peak)
  adv last
  exact Top.finishP (by slide_lll_reads)

theorem _root_.LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage.tidyMoveFrameP (w : Window) {m d} (B : Mat m d) (U : Change d) (fp p bp up dst us old pk : ℕ)
    (hf : 257 < fp) (frame : fp+96 ≤ p) (bHi : 257<bp) (uHi : 257<up) (dstHi : 257<dst)
    (bLo : bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp) (uLo : up+2*(d*d) ≤ fp ∨ fp+96 ≤ up)
    (dstLo : dst+2*(d*d) ≤ fp ∨ fp+96 ≤ dst) (hs : us<42)
    (bEnd : bp+2*(m*d) ≤ p) (uEnd : up+2*(d*d) ≤ p) (dstEnd : dst+2*(d*d) ≤ p)
    (lim : LLL.limit p m d < w.hi) (mh : m < w.hi) (dh : d < w.hi)
    (inner : Top.PRule w SlideTidy.code (LLL.owned p m d)
      [reg 160 m,reg 161 d,reg 164 p,basis p B,change (LLL.uBase p m d) U]
      [reg 216 (C5.tidy B U).localOps,reg 217 (C5.tidy B U).peak,change (LLL.uBase p m d) (C5.tidy B U).out]
      (SlideTidy.tidyFee B U))
    (wb : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width)
    (wu : ∀ i, bits (SlideWire.word (SlideWire.changeGrid U) i) ≤ (w.env 0).width)
    (wo : ∀ i, bits (SlideWire.word (SlideWire.changeGrid (C5.tidy B U).out) i) ≤ (w.env 0).width)
    (bill : (old+(C5.tidy B U).localOps).size ≤ (w.env 0).width)
    (peak : (max pk (C5.tidy B U).peak).size ≤ (w.env 0).width) :
    let r := C5.tidy B U
    ∃ fee, Top.PRule w (SlideMatrices.tidy 0 1 2 us 10) (lllArea fp p m d dst)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp us up,field fp 10 dst,field fp 11 p,
        field fp 12 old,field fp 13 pk,basis bp B,change up U]
      [change dst r.out,field fp 12 (old+r.localOps),field fp 13 (max pk r.peak)] fee := by
  intro r
  let c := LLL.uBase p m d
  obtain ⟨be,re,ue⟩ := SlideMemory.numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=c at re
  change c+2*(d*d) ≤ LLL.limit p m d at ue
  have first := bufferCopyP w B fp 0 1 2 11 bp p hf (by decide) (by decide) (by decide) (by decide)
    bHi (by omega) bLo (by omega) (by omega) (by omega) (Or.inr bEnd) mh dh wb
  have second := bufferCopyP w (SlideWire.changeGrid U) fp 1 1 us 42 up c hf (by decide) (by decide)
    (by omega) (by decide) uHi (by omega) uLo (by omega) (by omega) (by omega) (Or.inr (by omega)) dh dh wu
  have last := bufferCopyP w (SlideWire.changeGrid r.out) fp 1 1 42 10 c dst hf (by decide) (by decide)
    (by decide) (by decide) (by omega) dstHi (Or.inr (by omega)) (by omega) (by omega) (by omega) (Or.inl (by omega)) dh dh wo
  eapply Exists.intro
  apply Top.beginP
  adv (Kern.applyLayoutP w fp m d p hf (by omega) (by omega) lim.le)
  adv (Top.storeP w fp 42 c 194 (by decide) hf (by omega) (by omega))
  adv first
  adv second
  adv (basicLoadsP w fp 0 1 11 m d p hf (by omega) (by omega) (by omega) mh dh (by omega))
  adv inner
  adv (ShortPage.collectP w fp old pk r.localOps r.peak hf (by omega) bill peak)
  adv last
  exact Top.finishP (by slide_lll_reads)

theorem tidyFrameP (w : Window) {m d} (B : Mat m d) (U : Change d) (fp p bp up dst old pk : ℕ)
    (hf : 257 < fp) (bLo : fp+96 ≤ bp) (uLo : fp+96 ≤ up) (dstLo : fp+96 ≤ dst)
    (bEnd : bp+2*(m*d) ≤ p) (uEnd : up+2*(d*d) ≤ p) (dstEnd : dst+2*(d*d) ≤ p)
    (lim : LLL.limit p m d < w.hi) (mh : m < w.hi) (dh : d < w.hi)
    (inner : Top.PRule w SlideTidy.code (LLL.owned p m d)
      [reg 160 m,reg 161 d,reg 164 p,basis p B,change (LLL.uBase p m d) U]
      [reg 216 (C5.tidy B U).localOps,reg 217 (C5.tidy B U).peak,change (LLL.uBase p m d) (C5.tidy B U).out]
      (SlideTidy.tidyFee B U))
    (wb : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width)
    (wu : ∀ i, bits (SlideWire.word (SlideWire.changeGrid U) i) ≤ (w.env 0).width)
    (wo : ∀ i, bits (SlideWire.word (SlideWire.changeGrid (C5.tidy B U).out) i) ≤ (w.env 0).width)
    (bill : (old+(C5.tidy B U).localOps).size ≤ (w.env 0).width)
    (peak : (max pk (C5.tidy B U).peak).size ≤ (w.env 0).width) :
    let r := C5.tidy B U
    ∃ fee, Top.PRule w (SlideMatrices.tidy 0 1 2 24 10) (lllArea fp p m d dst)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 24 up,field fp 10 dst,field fp 11 p,
        field fp 12 old,field fp 13 pk,basis bp B,change up U]
      [change dst r.out,field fp 12 (old+r.localOps),field fp 13 (max pk r.peak)] fee :=
  ShortPage.tidyMoveFrameP w B U fp p bp up dst 24 old pk hf (by omega) (by omega) (by omega) (by omega)
    (Or.inr bLo) (Or.inr uLo) (Or.inr dstLo) (by decide) bEnd uEnd dstEnd lim mh dh inner wb wu wo bill peak

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
