import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourDecision

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideTour

private theorem chooseP {m d} (w : Window) (l : Tables m d) (P Q : Change d) (tag : Bool)
    (room : l.work<w.hi) (dh : d<w.hi)
    (wp : ∀ i, bits (SlideWire.word (SlideWire.changeGrid P) i) ≤ (w.env 0).width)
    (wq : ∀ i, bits (SlideWire.word (SlideWire.changeGrid Q) i) ≤ (w.env 0).width) :
    Top.PRule w branchText (chooseArea l) (chooseInputs l P Q tag) [change l.dst (if tag then Q else P)]
      (3+SlideFrameCopy.copyFee (2*(d*d))) := by
  have high : 256<w.hi := by tour_layout l
  have path (b : Bool) :
      let src := if b then l.q else l.p
      let slot := if b then 20 else 19
      let U := if b then Q else P
      InstallWindow.Safety w (SlideMatrices.copyMat 1 1 slot 10) (Known (chooseInputs l P Q tag)) := by
    intro src slot U
    have hs : 257<src := by cases b <;> dsimp [src] <;> tour_layout l
    have endAt : src+2*(d*d) ≤ w.hi := by cases b <;> dsimp [src] <;> tour_layout l
    have loc : src<w.hi := by cases b <;> dsimp [src] <;> tour_layout l
    have past : l.fp+48 < src := by cases b <;> dsimp [src] <;> tour_layout l
    have rule := Kern.copyPlaneP' w (SlideWire.changeGrid U) l.fp 1 1 slot 10 src l.dst (l.high) hs (l.resultRoom.high)
      (Or.inr past) (by cases b <;> decide) (by decide) (Or.inl (by (cases b <;> dsimp [src] <;> tour_layout l))) (by tour_layout l) (by decide)
      (by decide) (by cases b <;> decide) (by decide) dh dh endAt (by tour_layout l) loc (by tour_layout l) (by (cases b <;> assumption))
    intro u hu
    apply (InstallWindow.ofPFrag rule).safety u
    apply Journal.read (j := Journal.entry (chooseInputs l P Q tag)) (fun _ hit => known_of_mem hu hit)
    cases b <;> dsimp only [slot,src,U] <;> slide_read_sources
  apply recoverPaid (choosePaid l P Q tag)
  intro u hu
  have flag := (scalar_holds ..).mp hu.2.1
  cases tag with
  | false =>
    obtain ⟨v,k,run⟩ := path false u hu
    exact ⟨_,1+k+2,Steps.ifFalse (r := (9:R)) (by change ¬0<u 9; rw [flag]; decide) high
      (by change bits (u 9) ≤ _; rw [flag]; exact Nat.zero_le _) run⟩
  | true =>
    obtain ⟨v,k,run⟩ := path true u hu
    exact ⟨_,1+k,Steps.ifTrue (r := (9:R)) (by change 0<u 9; rw [flag]; decide) high
      (by change bits (u 9) ≤ _; rw [flag]; exact Top.bitsBelow (by omega : 1<w.hi)) run⟩

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· tour_select_reads l); (· intro t h; tour_select_bounds l)))
theorem candidateSelectP {m d W} (w : Window) (l : Tables m d) (i : ℕ) (P Q : Change d) (X Y : Mat m d)
    (inside : i<d) (room : l.work<w.hi) (dh : d<w.hi) (hw : 2*W+4≤(w.env 0).width)
    (xw : Rational.Width (gsSq X ⟨i,inside⟩) W) (yw : Rational.Width (gsSq Y ⟨i,inside⟩) W)
    (wp : ∀ t, bits (SlideWire.word (SlideWire.changeGrid P) t) ≤ (w.env 0).width)
    (wq : ∀ t, bits (SlideWire.word (SlideWire.changeGrid Q) t) ≤ (w.env 0).width) :
    Top.PRule w (seqs selectTexts) (selectArea l) (prepared l i P Q X Y)
      [field l.fp 17 (flag X Y i).toNat,change l.dst (if flag X Y i then Q else P)] (selectFee d) := by
  let b := flag X Y i
  apply Top.beginP
  rw [show selectFee d=3+(3+(3+(3+(21+(3+(3+SlideFrameCopy.copyFee (2*(d*d))+0)))))) by unfold selectFee; omega]
  adv (Top.loadP w l.fp 23 l.left 170 l.high (by tour_layout l) (by tour_layout l))
  adv (Top.loadP w l.fp 24 l.right 171 l.high (by tour_layout l) (by tour_layout l))
  adv (Top.loadP w l.fp 18 i 172 l.high (by tour_layout l) (inside.trans dh))
  adv (Top.loadP w l.fp 1 d 161 l.high (by tour_layout l) dh)
  adv (decisionP w X Y l i inside room dh hw xw yw)
  adv (Top.storeP w l.fp 17 b.toNat 9 (by decide) l.high (by tour_layout l) (by (cases b <;> dsimp <;> tour_layout l)))
  adv (chooseP w l P Q b room dh wp wq)
  exact Top.finishP (by tour_select_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
