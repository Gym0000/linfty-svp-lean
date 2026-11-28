import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTours
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInnerStart
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCalled

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInner

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· dsimp only [f] at *; loop_frame_reads l); (· intro j hj; loop_frame_bounds l)))
theorem loopStartP {m d k qs} (w : Window) (l : SlideShort.Layout m d k qs) (B : Mat m d) (fuel top : ℕ)
    (U : Change d) (room : loopFp l+96<w.hi) (dim : d<w.hi)
    (fuelWord : fuel.size ≤ (w.env 0).width) (words : ∀ i, bits (SlideWire.word (SlideWire.changeGrid U) i) ≤ (w.env 0).width) :
    Top.PFrag w (seqs enterLoop) (loopArea l top) (SlideMemory.Known (loopEntry l B fuel U))
      (SlideFuel.marked (view l B fuel top) U emptyLedger fuel) (enterFee d) := by
  let f := loopFp l
  have hf : 257<f := by dsimp [f,loopFp]; short_layout l
  have endU : l.up+2*(d*d) ≤ f := by dsimp [f,loopFp]; short_layout l
  have up : 257<l.up := by short_layout l
  have start : ∃ n, Top.PRule w (seqs enterLoop) (loopArea l top) (loopEntry l B fuel U) [] n := by
    eapply Exists.intro
    apply Top.beginP
    apply Top.advanceP (nestedStartP w f hf (by change loopFp l+41 < w.hi; omega))
    · loop_frame_reads l
    · intro j hj; dsimp only [f] at *; loop_frame_bounds l
    apply Top.advanceP (Kern.copyPlaneP' w (SlideWire.changeGrid U) f 1 1 3 10 l.up l.up hf up up (Or.inl (by omega))
      (by decide) (by decide) (Or.inl le_rfl) (by change loopFp l+50 < w.hi; omega) (by decide) (by decide)
      (by decide) (by decide) dim dim (by change f+96 < w.hi at room; omega)
      (by change f+96 < w.hi at room; omega) (by change f+96 < w.hi at room; omega)
      (by change f+96 < w.hi at room; omega) words)
    · dsimp only [f] at *; loop_frame_reads l
    · intro j hj; dsimp only [f] at *; loop_frame_bounds l
    adv (InstallWindow.loadWordP w f 9 fuel 8 hf (by change loopFp l+9 < w.hi; omega) fuelWord)
    adv (Top.loadP w f 12 0 216 hf (by change loopFp l+12 < w.hi; omega) (by omega))
    exact Top.finishP (by slide_read_sources)
  obtain ⟨_,path⟩ := start
  exact recoverPaid (startLoop l B fuel top U) (InstallWindow.ofPFrag path).safety

theorem loopP {m d k qs} (w : Window) (o : Oracle) (t : Text) (l : SlideShort.Layout m d k qs)
    (B : Mat m d) (fuel top : ℕ) (U : Change d) (room : loopFp l+96<w.hi) (dim : d<w.hi)
    (fuelWord : fuel.size ≤ (w.env 0).width) (words : ∀ i, bits (SlideWire.word (SlideWire.changeGrid U) i) ≤ (w.env 0).width)
    (capacity : (slideLoop o B k fuel U).calls.length ≤ qs.length ∧
      SlidePort.wordsUsed (slideLoop o B k fuel U).calls ≤ SlidePort.wordsUsed qs)
    (cost : ℕ → Change d → Ledger → ℕ)
    (measured : SlideFuel.Measured o B k (view l B fuel top) (SlideVisitV2.oneTourText t) cost fuel U emptyLedger)
    (tours : TourWindows w o B k (view l B fuel top) (SlideVisitV2.oneTourText t) fuel U emptyLedger)
    (bill : ((slideLoop o B k fuel U).localOps+1).size ≤ (w.env 0).width) :
    let r := slideLoop o B k fuel U
    Top.PFrag w (SlideVisitV2.slideLoopText t) (loopArea l top) (SlideMemory.Known (loopEntry l B fuel U))
      (SlideShort.WithHistory l (loopReturn l r) r.calls) (SlideFuel.total o B k cost fuel U emptyLedger+SlideLoopFrame.reserve d fuel) := by
  intro r
  apply recoverPaid (countedLoopV2 o t l B fuel top U capacity cost measured)
  intro u hu
  have hf : 257<loopFp l := by unfold loopFp; short_layout l
  obtain ⟨v,i,enter,_,_,ready⟩ := loopStartP w l B fuel top U room dim fuelWord words u hu
  obtain ⟨z,n,go,_,_,out⟩ := toursP w o B k (view l B fuel top) (SlideVisitV2.oneTourText t)
    cost fuel U emptyLedger (by omega) measured tours fuelWord (by simpa [emptyLedger] using bill) v ready
  have cash : r.localOps.size ≤ (w.env 0).width := (Nat.size_le_size (Nat.le_succ r.localOps)).trans bill
  have written := InstallWindow.storeWordP w (loopFp l) 12 r.localOps 216 (by decide) hf (by omega) cash
  obtain ⟨v',j,last,_,_,_⟩ := written z ⟨out.1.1.1,(scalar_holds ..).mpr (by simpa [emptyLedger,Ledger.afterRun] using out.2.1),trivial⟩
  exact ⟨v',i+(n+(j+0)),SlideLink.steps enterLoop _ (enter.seq (go.seq (last.seq (Steps.skip w v'))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
