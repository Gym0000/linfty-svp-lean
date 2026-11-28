import LinftySVP.Layered.Impl.ReduceBasis.SlideAskPrepare
import LinftySVP.Layered.Impl.ReduceBasis.SlideCopyPlaneFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open private startRegs from LinftySVP.Layered.Impl.ReduceBasis.SlideAskPrepare

def prepareFee (m d : ℕ) := 61+2*SlideFrameCopy.copyFee (2*(m*d))

theorem paidPrepare {m d} (a : Layout m d) (B : Mat m d) (x : Low) (ms ds bs old pk cnt : ℕ)
    (hm : ms<12) (hd : ds<12) (hb : bs<40) :
    PaidRule (seqs (prepareTexts ms ds bs)) (prepArea a) (inputs a B x ms ds bs old pk cnt) (prepared a B x ms ds old pk cnt) (prepareFee m d) := by
  have hf := a.high
  have endF := a.frameEnd
  have hi := a.input.high
  have hz := a.payload.high
  have zEnd := a.payload.ending
  have inEnd := a.input.ending
  have sf := a.input.separated
  have zf := a.payload.separated
  have gap := a.apart
  change a.src+2*(m*d) ≤ a.fp ∨ a.fp+96 ≤ a.src at sf
  change a.dst+(d+2*(m*d)) ≤ a.fp ∨ a.fp+96 ≤ a.dst at zf
  rw [show prepareFee m d=6+(10+(SlideFrameCopy.copyFee (2*(m*d))+(SlideFrameCopy.copyFee (2*(m*d))+(18+(3+(3+(3+(3+(3+(12+0)))))))))) by unfold prepareFee; omega]
  apply startPaid
  ask_prep_step advancePaid (SlideStraightCost.paid (moveField a.fp 52 15 a.dst hf) (show SlideStraightCost.price (SlideWorkspace.move 52 15)=some 6 from rfl))
  ask_prep_step advancePaid (SlideStraightCost.paid (addField a.fp 51 15 ds a.dst d hf) (show SlideStraightCost.price (SlideWorkspace.addSlot 51 15 ds)=some 10 from rfl))
  ask_prep_step advancePaid (paidCopyPlane B a.fp ms ds bs 51 a.src (a.dst+d) hf hi (by omega) (by omega) (by omega) (by decide) (by omega))
  ask_prep_step advancePaid (paidCopyPlane B a.fp ms ds bs 11 a.src a.work hf hi (by omega) (by omega) (by omega) (by decide) (Or.inr inEnd))
  ask_prep_step advancePaid (SlideStraightCost.paid (saveLow a.fp 88 x hf) (show SlideStraightCost.price (seqs (saves 88))=some 18 from rfl))
  ask_prep_step advancePaid (SlideStraightCost.paid (loadField a.fp 14 a.rp 140 hf) (show SlideStraightCost.price (SlideWorkspace.get 14 140)=some 3 from rfl))
  ask_prep_step advancePaid (SlideStraightCost.paid (loadField a.fp 52 a.dst 4 hf) (show SlideStraightCost.price (SlideWorkspace.get 52 4)=some 3 from rfl))
  ask_prep_step advancePaid (SlideStraightCost.paid (loadField a.fp 11 a.work 5 hf) (show SlideStraightCost.price (SlideWorkspace.get 11 5)=some 3 from rfl))
  ask_prep_step advancePaid (SlideStraightCost.paid (loadField a.fp ms m 6 hf) (show SlideStraightCost.price (SlideWorkspace.get ms 6)=some 3 from rfl))
  ask_prep_step advancePaid (SlideStraightCost.paid (loadField a.fp ds d 7 hf) (show SlideStraightCost.price (SlideWorkspace.get ds 7)=some 3 from rfl))
  ask_prep_step advancePaid (SlideStraightCost.paid (startRegs a.fp a.rp a.dst a.work m d) (show SlideStraightCost.price (Layered.block enterOps)=some 12 from rfl))
  exact finishPaid (by ask_prep_reads)

theorem prepare {m d} (a : Layout m d) (B : Mat m d) (x : Low) (ms ds bs old pk cnt : ℕ)
    (hm : ms<12) (hd : ds<12) (hb : bs<40) :
    Rule (seqs (prepareTexts ms ds bs)) (prepArea a) (inputs a B x ms ds bs old pk cnt) (prepared a B x ms ds old pk cnt) :=
  (paidPrepare a B x ms ds bs old pk cnt hm hd hb).fragment

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
