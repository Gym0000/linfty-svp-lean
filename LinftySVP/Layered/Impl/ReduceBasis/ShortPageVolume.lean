import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMeters
import LinftySVP.Layered.Impl.ReduceBasis.TopFillVolumePublic
import LinftySVP.Layered.Impl.ReduceBasis.TopDischarge

/-! The public volume array theorem at the actual inner-slide frame slots. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideShort
set_option maxHeartbeats 950000

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· gram_caller_reads); (· intro i hit; gram_caller_bounds)))
theorem volumeFrameP {m d} (w : Window) (B : Mat m d) (k fp p bp : ℕ) (hf : 257<fp)
    (avail : fp+96 ≤ p) (src : Buffer fp p bp (2*(m*d))) (kd : k≤d) (ad : SlideOracleV2.Admissible B)
    (lim : Gram.limit p m d < w.hi) (mh : m<w.hi) (dh : d<w.hi)
    (wd : Kern.Widths m (SlideGramSize.gramWidth B) (w.env 0).width)
    (vw : 2*SlideVolume.volumeWidth B+1 ≤ (w.env 0).width)
    (wide : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width)
    (fuel : (SlideInner.bitsOfVolume B k+1).size ≤ (w.env 0).width) :
    let b := SlideInner.bitsOfVolume B k
    ∃ f, Top.PRule w (SlideMatrices.volume 0 1 2 5 18 19) (SlideGram.volumeArea fp p m d)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 5 k,field fp 11 p,basis bp B]
      [field fp 18 (b+1),field fp 19 b] f := by
  intro b
  have en := src.ending
  have se := src.separated
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at se
  have ⟨n,t⟩ := SlideGram.extent p m d
  eapply Exists.intro
  apply Top.beginP
  adv (Kern.copyPlaneP' w B fp 0 1 2 11 bp p hf (src.high) (by omega)
    (by omega) (by decide) (by decide) (Or.inr en) (by omega) (by decide) (by decide) (by decide) (by decide)
    mh dh (by omega) (by omega) (by omega) (by omega) wide)
  adv (InstallWindow.basicLoadsP w fp 0 1 11 m d p hf (by omega) (by omega) (by omega) mh dh (by omega))
  adv (Top.loadP w fp 5 k 230 hf (by omega) (by omega))
  have raw := Top.fillVolumeArrayP w B p k (by omega) kd ad lim.le wd vw
  change Top.PRule w _ _ _ [reg 190 (b+1),reg 206 b] _ at raw
  adv raw
  adv (InstallWindow.storeWordP w fp 18 (b+1) 190 (by decide) hf (by omega) fuel)
  adv (InstallWindow.storeWordP w fp 19 b 206 (by decide) hf (by omega) ((Nat.size_le_size (Nat.le_succ b)).trans fuel))
  exact Top.finishP (by gram_caller_reads)

theorem initial_words {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let b := SlideInner.bitsOfVolume B k
    (b+1).size ≤ stdWidth a ∧ (SlideInner.initialDebit B k).size ≤ stdWidth a := by
  intro B k b
  let r := slide (@exactMV) B k
  have cap : r.localOps.size ≤ stdWidth a := (Nat.size_le_size
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))).trans ((suffix_ledger reach j large).1)
  have debit : SlideInner.initialDebit B k ≤ r.localOps := by
    dsimp only [r]; rw [SlideInner.slideModel]; exact Nat.le_add_right ..
  have sub : b+1 ≤ SlideInner.initialDebit B k := by
    have pos : 1 ≤ width B := by unfold C5.width; omega
    have h : width B+b ≤ arithmeticFee (width B+b) := Top.FillPeak.arithmeticGood _ ()
    change b+1 ≤ arithmeticFee (width B+b); omega
  exact ⟨(Nat.size_le_size (sub.trans debit)).trans cap,(Nat.size_le_size debit).trans cap⟩

theorem volume_page {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let b := SlideInner.bitsOfVolume B k
    ∀ w, (Placements.pageBudget a fp 0).fits w →
      ∃ f, Top.PRule w (SlideMatrices.volume 0 1 2 5 18 19) (SlideGram.volumeArea l.work (l.work+96) a.n (a.n-j.val))
        [reg 3 l.work,field l.work 0 a.n,field l.work 1 (a.n-j.val),field l.work 2 l.bp,field l.work 5 k,
         field l.work 11 (l.work+96),basis l.bp B] [field l.work 18 (b+1),field l.work 19 b] f := by
  intro B k l b w fit
  have wd := Top.widths_down ((C5.Widths.projected_kernel_std reach j 0).operands) (show SlideGramSize.gramWidth B ≤ SlideSizeBounds.dataWidth B by
    unfold SlideSizeBounds.dataWidth; omega) (Top.gramWidth_pos B)
  have cap := std_in_page fit
  have wb : width B ≤ (C5.Widths.scale a)^462 := C5.Widths.projected_power reach j
  have hd := (Nat.sub_le a.n j.val).trans (C5.Widths.dimension a)
  have width : 2*SlideVolume.volumeWidth B+1 ≤ (C5.Widths.scale a)^480 := by
    calc
      _ ≤ 2*(6*((C5.Widths.scale a)^462)*(C5.Widths.scale a)+2*((C5.Widths.scale a)^462)+2)+1 := by
        unfold SlideVolume.volumeWidth; gcongr
      _ ≤ _ := by c5_width_bound (C5.Widths.two a)
  have top := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at top
  have dd : a.n-j.val ≤ a.n := Nat.sub_le ..
  have lim : Gram.limit (l.work+96) a.n (a.n-j.val) < w.hi := by
    unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    nlinarith
  have dimh : a.n < w.hi := by nlinarith
  apply volumeFrameP w B k l.work (l.work+96) l.bp (by short_layout l) le_rfl
    ⟨⟨by short_layout l,Or.inl (by short_layout l)⟩,by short_layout l⟩ (block_range large).2.2
    (SlideOracleV2.round_suffix A reach.1.1 j) lim dimh (by omega)
    ⟨wd.one,wd.le.trans cap,wd.bin.trans cap,wd.dot.trans cap,wd.rnd.trans cap⟩
    ((C5.Widths.std width (by decide)).trans cap) (C5.Widths.plane_of_width _ ((C5.Widths.std wb (by decide)).trans cap))
    ((initial_words reach j large).1.trans cap)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
