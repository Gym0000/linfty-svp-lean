import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMeters
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAskFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open private SlideShort.clearLow from LinftySVP.Layered.Impl.ReduceBasis.SlideShortOpening

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· inner_start_reads); (· intro i h; inner_start_bounds)))
theorem nestedStartP (w : Window) (fp : ℕ) (hf : 257 < fp) (frame : fp+41 < w.hi) :
    Top.PRule w SlideCalls.enterNested (SlideNested.startArea fp) [reg 3 fp] (SlideNested.initialized fp) 26 := by
  have zero : Top.PRule w (Layered.block SlideShort.zeroOps) (Finset.Ico 4 10) [] SlideShort.low.regs 6 := by
    apply Top.fillBlockP _ _ (PhysicalRule.uniform SlideShort.clearLow)
    intro u _
    simp [SlideShort.zeroOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]
    window_close
  apply Top.beginP
  refine Top.PFrag.fee (f := 6+(4+(4+(4+(4+(4+0)))))) ?_ le_rfl
  apply Top.advanceP zero
  · slide_read_sources
  · intro i h; inner_start_bounds
  adv (Top.setP w fp 12 0 hf (by omega) (by omega))
  adv (Top.setP w fp 13 0 hf (by omega) (by omega))
  adv (Top.setP w fp 17 0 hf (by omega) (by omega))
  adv (Top.setP w fp 40 0 hf (by omega) (by omega))
  adv (Top.setP w fp 41 1 hf (by omega) (by omega))
  exact Top.finishP (by inner_start_reads)

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· debit_reads); (· debit_sub)))
theorem innerDebitP {m d} (w : Window) (B : Mat m d) (fp bp b : ℕ) (hf : 257<fp)
    (room : Apart fp bp (2*(m*d))) (frame : fp+50<w.hi) (mh : m<w.hi) (dh : d<w.hi)
    (ptr : bp<w.hi) (last : bp+2*(m*d)≤w.hi) (wide : width B ≤ (w.env 0).width)
    (fee : (arithmeticFee (width B+b)).size ≤ (w.env 0).width) :
    Top.PRule w SlideNested.debitText (feeWrites fp)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 12 0,field fp 13 0,field fp 19 b,basis bp B]
      [field fp 12 (arithmeticFee (width B+b)),field fp 13 (width B+b)] (SlideNested.debitTime B) := by
  let x := Meter.matrix 0 1 2 bp B
  let t := [SlideWorkspace.set 50 0,x.text,SlideWorkspace.addSlot 50 50 19,SlideWorkspace.charge 50 12 13]
  let depth := width B+b
  have size := (Nat.size_le_size (show depth ≤ arithmeticFee depth from Top.FillPeak.arithmeticGood depth ())).trans fee
  have bw := (Nat.size_le_size (Nat.le_add_right (width B) b)).trans size
  have bh := room.high
  have bf := room.separated
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  have data := InstallWindow.meterTermP w x fp 0 hf frame
    ⟨room.high,by omega,by omega,by omega,mh,dh,ptr,last,bw,C5.Widths.entry_of_width B wide⟩ (by simpa [x,Meter.amount] using bw)
  change Top.PRule w x.text (meterWrites fp) _ [field fp 50 (0+width B)] _ at data
  rw [Nat.zero_add] at data
  let start := [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 12 0,field fp 13 0,field fp 19 b,basis bp B]
  have safe : ∃ F, Top.PRule w (seqs t) (feeWrites fp) start [] F := by
    eapply Exists.intro
    apply Top.beginP
    adv₂ (Top.setP w fp 50 0 hf frame (by omega))
    apply Top.advanceP data
    · debit_reads
    · exact Finset.subset_union_left
    adv₂ (InstallWindow.addFieldWordsP w fp 50 50 19 (width B) b hf frame (by omega) frame size)
    adv₂ (InstallWindow.chargeFrameP w fp depth hf frame size fee)
    exact Top.finishP (by slide_read_sources)
  apply recoverPaid (SlideNested.debit B fp bp b hf room)
  intro u hu
  obtain ⟨_,run⟩ := safe
  obtain ⟨v,n,st,_,_,_⟩ := run u hu
  refine ⟨v,n,Grid.Link.steps (s := seqs t) (t := SlideNested.debitText) ?_ st⟩
  intro pc
  simp [t,x,Meter.text,SlideNested.debitText,SlideCalls.fee,seqs,Grid.Link.fragment_seq,Grid.Link.size_seq,
    List.append_assoc,Nat.add_assoc,SlideCalls.localOps,SlideCalls.peak]

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
