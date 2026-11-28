import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortMoveStages
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortDualKernel

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Moves
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideMove RuleReplay
open private SlideVisitV2.childRunV2 SlideVisitV2.invokeChildV2 from LinftySVP.Layered.Impl.ReduceBasis.SlideMoveBranchV2

replay_short_rule child from SlideVisitV2.childRunV2 replacing [
  Paid => FixedPaid,SlideVisitV2.Visit => CheckedVisit,SlideVisitV2.primal => Primal.atVisit,SlideVisitV2.dual => Dual.atVisit]

replay_short_rule invoke from SlideVisitV2.invokeChildV2 replacing [
  Paid => FixedPaid,SlideVisitV2.Visit => CheckedVisit,SlideVisitV2.childRunV2 => child,
  SlideSingle.invoke => Dual.single,SlideInstall.keepPaid => Invoke.keepPaid]

replay_short_rule choose from SlideVisitV2.chooseV2 replacing [
  Paid => FixedPaid,SlideVisitV2.Visit => CheckedVisit,SlideVisitV2.invokeChildV2 => invoke,
  Fragment => Sweeps.FixedFrag,SlideMemory.Rule => Fields.FixedRule,SlideMemory.loadField => Fields.load,
  SlideStraightCost.paid => Sweeps.price,SlideInstall.keepPaid => Invoke.keepPaid,SlideSwitch.skip => Sweeps.skip,
  Paid.no => Tours.no,Paid.yes => Tours.yes,Paid.widen => Tours.widen,Paid.seq => Tours.seq]

theorem all : MoveFamily := by
  intro m d n hist o s hi l B U i side vst
  let old := vst.toVisit
  have c := (choose o s l B U i side vst).recover (branchSpec o s l B U i side old) (fun _ h => h)
  have e := finish o s l B U i side old
  replay_short_instance (SlideVisitV2.move o s l B U i side old)
    replacing [Paid => @FixedPaid,SlideLink.paid => @Sweeps.linked,Paid.seq => @Tours.seq,Paid.widen => @Tours.widen]
    calls [] stages [start => (start o s l B U i side old),prep => (project o s l B U i side old),selected => c,last => e]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Moves
