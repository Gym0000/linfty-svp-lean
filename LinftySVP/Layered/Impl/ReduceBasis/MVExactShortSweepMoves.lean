import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSweepControl

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Sweeps
open Algorithm Structured Kit ArrayKernel C5 SlideSteps RuleReplay
open private SlideSweepFrame.itemCountV2 SlideSweepFrame.countTailV2 from LinftySVP.Layered.Impl.ReduceBasis.SlideCountedSweepV2

replay_short_with move (moves : Moves.MoveFamily) from SlideSweepFrame.moveV2 replacing [
  Paid => @FixedPaid,SlideVisitV2.Visit => @Moves.CheckedVisit,SlideVisitV2.atMove => @Moves.atMove,
  SlideVisitV2.invokeMoveV2 => @Moves.invokeMove moves,SlideInstall.keepPaid => @Invoke.keepPaid,
  SlideLink.paid => @linked,SlideSweepFrame.stage => @stage,SlideStraightCost.paid => @price,
  SlideSwitch.skip => @skip,Paid.seq => @Tours.seq,Paid.widen => @Tours.widen]
replay_short_with item (moves : Moves.MoveFamily) from SlideSweepFrame.itemCountV2 replacing [
  Paid => @FixedPaid,SlideVisitV2.Visit => @Moves.CheckedVisit,SlideSweepFrame.moveV2 => @move moves]
replay_short_with iterations (moves : Moves.MoveFamily) from SlideSweepFrame.countTailV2 replacing [
  Paid => @FixedPaid,SlideVisitV2.Visit => @Moves.CheckedVisit,SlideSweepFrame.itemCountV2 => @item moves,
  Fragment => @FixedFrag,Fragment.weaken => @weaken,SlideSweep.preparePath => @prepare,
  SlideSweep.tickPath => @tick,SlideStraightCost.paid => @price,Paid.done => @Tours.done,
  Paid.more => @Tours.more,Paid.seq => @Tours.seq,Paid.widen => @Tours.widen]
replay_short_with sweep (moves : Moves.MoveFamily) from SlideSweepFrame.runCountedV2 replacing [
  Paid => @FixedPaid,SlideVisitV2.Visit => @Moves.CheckedVisit,SlideSweepFrame.itemCountV2 => @item moves,
  SlideSweepFrame.countTailV2 => @iterations moves,Fragment => @FixedFrag,SlideLink.paid => @linked,
  SlideSweepFrame.opening => @opening,SlideSweep.resetPath => @reset,SlideSweep.preparePath => @prepare,
  SlideSweep.beginPath => @beginStep,SlideStraightCost.paid => @price,SlideSwitch.skip => @skip,
  Paid.seq => @Tours.seq,Paid.widen => @Tours.widen]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Sweeps
