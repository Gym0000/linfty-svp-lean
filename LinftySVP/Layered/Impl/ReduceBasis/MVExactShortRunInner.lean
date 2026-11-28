import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunVolume
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunLedger
import LinftySVP.Layered.Impl.ReduceBasis.ShortPagePrefix

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage

theorem short_slide_ledger {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) {w : Window} (fit : (shortBudget child D).fits w) :
    let r := slide (@basicMV) D (half d)
    r.localOps.size ≤ (w.env 0).width ∧ r.peak.size ≤ (w.env 0).width := by
  intro r
  let s := shortVia (@basicMV) D (half d)
  have work : s.work.size ≤ (w.env 0).width := by
    have wi : shortWords m d (width D)+_+2 ≤ _ := fit.2
    exact (short_work_bits D large ad).trans (by omega)
  have le : r.localOps ≤ s.localOps := by
    dsimp only [s]; rw [SlideShort.model]; change r.localOps ≤ r.localOps+_+_; omega
  have pk : r.peak ≤ s.peak := by
    dsimp only [s]; rw [SlideShort.model]; exact (le_max_left ..).trans (le_max_left ..)
  exact ⟨(Nat.size_le_size (le.trans (Nat.le_add_right s.localOps _))).trans work,
    (Nat.size_le_size (pk.trans (Top.FillPeak.shortGood (@basicMV) (fun B => Top.FillPeak.basicGood B) D (half d)))).trans work⟩

/-- Canonical inner prologue up to the real loop preparation, including the
volume computation, debit meters and identity matrix. -/
theorem short_inner_prefix {m d} (B : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible B)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget child B).fits w) :
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    Top.PRule w (seqs SlideInner.texts) (SlideInner.prefixArea l)
      (childInputs l B) (SlideInner.prepared l B) (SlideInner.prefixFee l B) := by
  intro k l
  let b := SlideInner.bitsOfVolume B k
  obtain ⟨pad,dim,dHigh,fuel,word⟩ := short_window_room B child high ad w fit
  change l.work+672+100*(m+d+2)^2 ≤ w.hi at pad
  have kd : k≤d := (SlideOracleV2.half_range large).2.2
  have hfp : 257<l.work := by short_layout l
  have work : l.work+96<w.hi := by omega
  let x := m+d+2
  have price : 2*SlideVolume.volumeWidth B+1 ≤ shortWords m d (width B) := by
    apply (le_trans _ (Nat.mul_le_mul_right (width B+2) (Nat.pow_le_pow_right (show 0<x by omega) (by decide : 5≤256))))
    dsimp only [SlideVolume.volumeWidth,x]
    ring_nf; omega
  have vw := price.trans word
  have wide : width B ≤ (w.env 0).width := by unfold SlideVolume.volumeWidth at vw; omega
  have debitLe : SlideInner.initialDebit B k ≤ (slide (@basicMV) B k).localOps := by
    rw [SlideInner.slideModel]; exact Nat.le_add_right .. 
  have init := (Nat.size_le_size debitLe).trans ((short_slide_ledger B large ad child fit).1)
  have gram := short_gram_widths B
  have wd : Kern.Widths m (ShortPage.gramData B) (w.env 0).width :=
    ⟨gram.one,gram.le.trans word,gram.bin.trans word,gram.dot.trans word,gram.rnd.trans word⟩
  have lim : Gram.limit (l.work+96) m d < w.hi := by
    unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    ring_nf at pad ⊢; omega
  have debit := innerDebitP w B l.work l.bp b hfp ⟨by short_layout l,Or.inl (by short_layout l)⟩
    (by omega) dim dHigh (by short_layout l) (by short_layout l) wide init
  have iden := Kern2.identityFrameP w l.work (d) l.up hfp (by short_layout l)
    (by omega) (by short_layout l) dHigh
  obtain ⟨f,volume⟩ := shortVolumeFrame w B k l.work (l.work+96) l.bp hfp le_rfl
    ⟨⟨by short_layout l,Or.inl (by short_layout l)⟩,by short_layout l⟩ kd ad lim dim dHigh
    wd (ShortPage.gram_operands B ad.independent) vw (C5.Widths.plane_of_width _ wide) (Top.abBelow fuel)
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

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
