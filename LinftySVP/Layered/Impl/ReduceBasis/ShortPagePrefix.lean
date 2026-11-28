import LinftySVP.Layered.Impl.ReduceBasis.ShortPageVolume
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInnerStart
import LinftySVP.Layered.Impl.ReduceBasis.Kern2Identity

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideShort

theorem inner_prefix_page {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257<fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    ∀ w, (Placements.pageBudget a fp 0).fits w →
      Top.PRule w (seqs SlideInner.texts) (SlideInner.prefixArea l)
        (childInputs l B) (SlideInner.prepared l B) (SlideInner.prefixFee l B) := by
  intro B k l w fit
  let b := SlideInner.bitsOfVolume B k
  have top := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at top
  have pos := Nat.one_le_pow 2 (a.n+2) (by omega)
  have work : l.work+96<w.hi := by omega
  have dim : a.n < w.hi := by nlinarith
  have hfp : 257 < l.work := by short_layout l
  have wide := (C5.Widths.std (C5.Widths.projected_power reach j) (by decide)).trans (std_in_page fit)
  have debit := innerDebitP w B l.work l.bp b hfp ⟨by short_layout l,Or.inl (by short_layout l)⟩
    (by omega) dim (by omega) (by short_layout l) (by short_layout l) wide ((initial_words reach j large).2.trans (std_in_page fit))
  have iden := Kern2.identityFrameP w l.work (a.n-j.val) l.up hfp (by short_layout l)
    (by omega) (by short_layout l) (by omega)
  obtain ⟨f,volume⟩ := volume_page reach j large fp high w fit
  change Top.PRule w _ (SlideGram.volumeArea l.work (l.work+96) a.n (a.n-j.val))
    [reg 3 l.work,field l.work 0 a.n,field l.work 1 (a.n-j.val),field l.work 2 l.bp,field l.work 5 k,
      field l.work 11 (l.work+96),basis l.bp B] [field l.work 18 (b+1),field l.work 19 b] f at volume
  have run : ∃ n, Top.PRule w (seqs SlideInner.texts) (SlideInner.prefixArea l) (childInputs l B) [] n := by
    eapply Exists.intro
    apply Top.beginP
    apply Top.advanceP (nestedStartP w l.work hfp (by omega))
    · slide_inner_reads l
    · exact (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
    apply Top.advanceP volume
    · slide_inner_reads l
    · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
    apply Top.advanceP debit
    · slide_inner_reads l
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    apply Top.advanceP iden
    · slide_inner_reads l
    · exact Finset.subset_union_right
    exact Top.finishP (by slide_read_sources)
  obtain ⟨_,path⟩ := run
  exact recoverPaid (SlideInner.prefixPaid l B) (InstallWindow.ofPFrag path).safety

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
