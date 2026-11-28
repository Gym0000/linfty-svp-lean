import LinftySVP.Layered.Impl.ReduceBasis.TopFillVolumePublic

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (reg field basis)

theorem fillBlockLengthP (w : Window) (d : ℕ) (high : 256<w.hi) (val : 2*d+3<w.hi) :
    PRule w (Layered.block blockLengthOps) {141,142} [reg 140 d] [reg 141 (blockLength d)] 5 := by
  apply fillBlockP blockLengthOps _ (SlideMemory.PhysicalRule.uniform (blockLengthField d))
  intro u h
  simp [blockLengthOps,safeBlock,safeOp,Op.instruction,Op.eval,Named.Op.lower,bank,
    memoryAddresses,operands,Finsupp.update_apply,(SlideMemory.scalar_holds ..).mp h.1]
  (repeat' apply And.intro) <;> first | window_close | exact bitsBelow (by omega)

def fillHistoryFee {m d} (B : Mat m d) :=
  3+(5+(3+(fillVolumeFee B (blockLength d)+(14+(14+(14+(8+(10+(8+0)))))))))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· top_history_reads); (· intro i h; top_history_bounds)))
theorem fillHistoryP (w : Window) {m d} (B : Mat m d) (fp cp src : ℕ) (hf : 257<fp) (room : fp+96 ≤ cp)
    (buf : SlideMemory.Buffer fp cp src (2*(m*d))) (hd : 64≤d)
    (ad : SlideOracleV2.Admissible B) (lim : Gram.limit cp m d≤w.hi)
    (cap : SlidePort.Entry.shortVia.slots (shortArgs B)+2*d+5<w.hi)
    (wd : Kern.Widths m (SlideGramSize.gramWidth B) (w.env 0).width)
    (vw : 2*SlideVolume.volumeWidth B+1≤(w.env 0).width)
    (wide : ∀ i, bits (SlideWire.word B i)≤(w.env 0).width) :
    PRule w measureHistory (historyArea fp cp m d) (historyInputs B fp cp src)
      [field fp 34 (blockLength d),field fp 35 (SlidePort.Entry.shortVia.slots (shortArgs B))] (fillHistoryFee B) := by
  let k := blockLength d
  let q := d-k
  let n := k-1-q
  let fuel := SlideHistory.rounds B k
  have srcHigh := buf.high
  have srcFrame := buf.separated
  change src+2*(m*d) ≤ fp ∨ fp+96 ≤ src at srcFrame
  have slots : SlidePort.Entry.shortVia.slots (shortArgs B)=fuel*(n+3)+1 := by
    simp only [SlidePort.Entry.slots,shortArgs,reservedTours,fuel,k,n,q]
  have kd : k≤d := (C5.block_range hd).2.2
  have fN : fuel≤fuel*(n+3)+1 := by have := Nat.le_mul_of_pos_right fuel (by omega : 0<n+3); omega
  have dims := lim
  unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at dims
  rw [slots] at cap ⊢
  unfold fillHistoryFee
  apply beginP
  stp advanceP (loadP w fp 18 d 140 hf (by omega) (by omega))
  stp advanceP (fillBlockLengthP w d (by omega) (by omega))
  stp advanceP (storeP w fp 34 k 141 (by decide) hf (by omega) (by omega))
  stp advanceP (fillVolumeP w B fp cp src k hf room buf kd ad lim (by change fuel<w.hi; omega) wd vw wide)
  stp advanceP (subNatP w fp 36 18 34 d k hf (by omega) (by omega) (by omega) (by omega) (by omega))
  stp advanceP (subNatP w fp 37 34 41 k 1 hf (by omega) (by omega) (by omega) (by omega) (by omega))
  stp advanceP (subNatP w fp 37 37 36 (k-1) q hf (by omega) (by omega) (by omega) (by omega) (by dsimp [q]; omega))
  stp advanceP (offsetP w fp 37 37 n 3 hf (by omega) (by omega) (by dsimp [n,q]; omega))
  stp advanceP (mulSlotP w fp 35 33 37 fuel (n+3) hf (by omega) (by omega) (by dsimp [n,q]; omega) (by omega) (by omega) (by omega) (by omega))
  stp advanceP (offsetP w fp 35 35 (fuel*(n+3)) 1 hf (by omega) (by omega) (by omega))
  exact finishP (by top_history_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
