import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSweepMoves
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortTourNumeric

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Tours
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner RuleReplay

replay_short_with dual (moves : Moves.MoveFamily) from SlideTourFrame.dualV2 replacing [
  Paid => @FixedPaid,SlideVisitV2.Visit => @Moves.CheckedVisit,SlideVisitV2.atMove => @Moves.atMove,
  SlideVisitV2.invokeMoveV2 => @Moves.invokeMove moves,SlideInstall.keepPaid => @Invoke.keepPaid]

replay_short_with compare (moves : Moves.MoveFamily) from SlideTourFrame.fromSweepV2 replacing [
  Paid => @FixedPaid,PaidRule => @FixedRule,SlideVisitV2.Visit => @Moves.CheckedVisit,
  SlideTourFrame.opening => @opening,SlideTourFrame.sweepText => @invokeSweep,SlideTourFrame.dualV2 => @dual moves,
  SlideTour.candidates => @candidates,SlideInstall.keepPaid => @Invoke.keepPaid,SlideLink.paid => @Sweeps.linked,
  Paid.seq => @seq,Paid.widen => @widen]

replay_short_with measured (moves : Moves.MoveFamily) from SlideVisitV2.measured replacing [
  Paid => @FixedPaid,SlideFuel.Measured => @Verified,SlideVisitV2.Visit => @Moves.CheckedVisit,
  SlideSweepFrame.runCountedV2 => @Sweeps.sweep moves,SlideTourFrame.fromSweepV2 => @compare moves,
  SlideOneTour.oneV2 => @oneTour,Paid.widen => @widen]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Tours
