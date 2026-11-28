import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAskFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideAsk

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· ask_prep_reads); (· intro i h; ask_prep_bounds)))
theorem prepareAskP {m d} (w : Window) (a : SlideAsk.Layout m d) (B : Mat m d) (x : Low)
    (ms ds bs old pk cnt : ℕ) (hm : ms<12) (hd : ds<12) (hb : bs<40)
    (mb : m<w.hi) (db : 2*d<w.hi) (top : a.work+2*(m*d)<w.hi)
    (low : LowFits w x) (wide : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width) :
    ∃ f, Top.PRule w (seqs (prepareTexts ms ds bs)) (prepArea a)
      (inputs a B x ms ds bs old pk cnt) (prepared a B x ms ds old pk cnt) f := by
  have hf := a.high
  have fe := a.frameEnd
  have hi := a.input.high
  have zEnd := a.payload.ending
  have inEnd := a.input.ending
  have sf := a.input.separated
  have zf := a.payload.separated
  have gap := a.apart
  have rh := a.header.high
  have re := a.order
  change a.src+2*(m*d) ≤ a.fp ∨ a.fp+96 ≤ a.src at sf
  change a.dst+(d+2*(m*d)) ≤ a.fp ∨ a.fp+96 ≤ a.dst at zf
  eapply Exists.intro
  apply Top.beginP
  adv (Top.moveP w a.fp 52 15 a.dst hf (by omega) (by omega) (by omega))
  adv (Top.addSlotP w a.fp 51 15 ds a.dst d hf (by omega) (by omega) (by omega) (by omega))
  adv (copyAskPlaneP w B a.fp ms ds bs 51 a.src (a.dst+d) hf hi (by omega)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    mb (by omega) (by omega) (by omega) (by omega) (by omega) wide)
  adv (Kern.copyPlaneP' w B a.fp ms ds bs 11 a.src a.work hf hi (by omega)
    (by omega) (by omega) (by decide) (Or.inr inEnd) (by omega) (by omega) (by omega) (by omega) (by decide)
    mb (by omega) (by omega) (by omega) (by omega) (by omega) wide)
  adv (saveLowP w a.fp 88 x hf (by omega) low)
  adv (Top.loadP w a.fp 14 a.rp 140 hf (by omega) (by omega))
  adv (Top.loadP w a.fp 52 a.dst 4 hf (by omega) (by omega))
  adv (Top.loadP w a.fp 11 a.work 5 hf (by omega) (by omega))
  adv (Top.loadP w a.fp ms m 6 hf (by omega) (by omega))
  adv (Top.loadP w a.fp ds d 7 hf (by omega) (by omega))
  adv (startAskP w a.fp a.rp a.dst a.work m d hf (by omega) (by omega)
    (by omega) mb db top)
  exact Top.finishP (by ask_prep_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
