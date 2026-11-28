import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCollect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideAsk
open private SlideAsk.patchRule SlideAsk.resumeFrame from LinftySVP.Layered.Impl.ReduceBasis.SlideAskCommit

private theorem patchStoreP (w : Window) (rp ptr : ℕ) (hf : 257 < rp) (loc : rp+2 < w.hi) (top : ptr < w.hi) :
    Top.PRule w (Layered.block SlideDurable.patchOps) {142,140,rp+2} [reg 140 rp,reg 141 ptr] [] 3 := by
  intro u h
  simp only [known_cons,known_nil,reg,scalar_holds,and_true] at h
  have idx : ((rp : ℤ)+2).toNat=rp+2 := by omega
  refine ⟨_,3,Steps.block _ ?_,le_rfl,evalBlock_frame ?_,trivial⟩
  · simp [SlideDurable.patchOps,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,h.1,h.2,idx]
    window_close
  · simp [SlideDurable.patchOps,writesIn,Named.Op.lower,bank,Op.eval,Op.writeAddress,Finsupp.update_apply,h.1,idx]

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_reads); (· intro i h; simp [SlideDurable.writes] at *; omega)))
private theorem patchAskP {m d} (w : Window) (B : Mat m d) (z : Coeff d) (ops fp rp zp old : ℕ)
    (hf : 257<fp) (hr : 257<rp) (gap : rp+5 ≤ zp) (frame : fp+51 < w.hi) (endZ : zp+d<w.hi) :
    Top.PRule w (seqs SlideDurable.patchTexts) (SlideDurable.writes rp)
      ([reg 3 fp,field fp 14 rp,field fp 51 (zp+d)]++recordWords B z rp zp old ops)
      (recordWords B z rp zp (zp+d) ops) 9 := by
  let inp := [reg 3 fp,field fp 14 rp,field fp 51 (zp+d)]++recordWords B z rp zp old ops
  have run : Top.PRule w (seqs SlideDurable.patchTexts) (SlideDurable.writes rp) inp [] (3+(3+(3+0))) := by
    apply Top.beginP
    apply Top.advanceP (Top.loadP w fp 14 rp 140 hf (by omega) (by omega))
    · slide_read_sources
    · intro i h; simp [SlideDurable.writes] at *; omega
    adv₂ (Top.loadP w fp 51 (zp+d) 141 hf frame endZ)
    adv₂ (patchStoreP w rp (zp+d) hr (by omega) endZ)
    exact Top.finishP (by slide_read_sources)
  exact Top.fillResultP run (PhysicalRule.uniform (SlideAsk.patchRule B z ops fp rp zp old hf hr gap))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· ask_reads); (· intro i h; ask_bounds)))
theorem commitAskP {m d} (w : Window) (B : Mat m d) (z : Coeff d) (x : Low)
    (fp rp dst p ops old pk fee peak cnt ms ds os : ℕ)
    (hr : Apart fp rp 5) (payload : Apart fp dst (d+2*(m*d))) (hf : 257<fp) (gap : rp+5 ≤ dst)
    (hm : ms<12) (hd : ds<12) (ol : 17 ≤ os) (oh : os<40)
    (fr : fp+96 < w.hi) (last : dst+d+2*(m*d)<w.hi) (cm : cnt+1<w.hi) (mh : m<w.hi) (dh : d<w.hi)
    (low : LowFits w x) (bill : (old+fee).size ≤ (w.env 0).width)
    (paidPeak : (max pk peak).size ≤ (w.env 0).width) :
    ∃ f, Top.PRule w (seqs (returnTexts ms ds os)) (returnArea fp rp os)
      (returnArgs B z x fp rp dst p ops old pk fee peak cnt ms ds)
      (returned B z x fp rp dst ops old pk fee peak cnt os) f := by
  have rh := hr.high
  have rs := hr.separated
  have zs := payload.separated
  change rp+5 ≤ fp ∨ fp+96 ≤ rp at rs
  change dst+(d+2*(m*d)) ≤ fp ∨ fp+96 ≤ dst at zs
  have resume : Top.PRule w (Layered.block resumeOps) {150,3} [reg 8 fp] [reg 3 fp] 2 := by
    apply Top.fillBlockP _ _ (PhysicalRule.uniform (SlideAsk.resumeFrame fp))
    intro u h
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
    simp [resumeOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,h]
    window_close
  eapply Exists.intro
  apply Top.beginP
  adv resume
  adv (restoreLowP w fp 88 x hf (by omega) low)
  adv (collectP w fp old pk fee peak hf (by omega) bill paidPeak)
  apply Top.advanceListP (ts := SlideDurable.patchTexts)
    (patchAskP w B z ops fp rp dst p hf rh gap (by omega) (by omega))
  · ask_reads
  · intro i h; ask_bounds
  have two := Top.twoWordsP w fp 53 ms ds m d hf (by omega) (by omega) (by omega) mh dh
    (by omega : m*d+m*d<w.hi)
  rw [←two_mul] at two
  adv two
  adv (Top.addSlotP w fp 15 51 53 (dst+d) (2*(m*d)) hf (by omega) (by omega) (by omega) last)
  adv (Top.offsetP w fp 14 14 rp 5 hf (by omega) (by omega) (by omega))
  adv (Top.offsetP w fp 16 16 cnt 1 hf (by omega) (by omega) cm)
  adv (Top.moveP w fp os 52 dst hf (by omega) (by omega) (by omega))
  exact Top.finishP (by ask_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
