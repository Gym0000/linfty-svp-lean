import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortDualStages
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPrimalKernel

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Dual
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideDualMove RuleReplay
open private SlideVisitV2.primalStep from LinftySVP.Layered.Impl.ReduceBasis.SlideDualVisitV2

replay_short_rule single from SlideSingle.invoke replacing [
  Paid => FixedPaid,SlideInvoke.transaction => Invoke.transaction,SlideInstall.keepPaid => Invoke.keepPaid,
  Paid.widen => Tours.widen]

replay_short_rule primalCall from SlideVisitV2.primalStep replacing [
  Paid => FixedPaid,SlideVisitV2.Visit => Moves.CheckedVisit,SlideVisitV2.primal => Primal.atVisit,
  SlideSingle.invoke => single,SlideInstall.keepPaid => Invoke.keepPaid]

replay_short_rule atVisit from SlideVisitV2.dual replacing [Paid => FixedPaid,SlideVisitV2.Visit => Moves.CheckedVisit] := by
  intro m d hist o s hi B l vst
  have v := vst.toVisit
  have c := (primalCall o s B l vst).recover (childSpec o s B l v) (fun _ h => h)
  have e := finish o s B l v
  replay_short_instance (SlideVisitV2.dual o s B l v)
    replacing [Paid => @FixedPaid,SlideLink.paid => @Sweeps.linked,Paid.seq => @Tours.seq,Paid.widen => @Tours.widen]
    calls [] stages [start => (start o s B l v),pre => (before o s B l v),sub => c,endAt => e]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Dual
