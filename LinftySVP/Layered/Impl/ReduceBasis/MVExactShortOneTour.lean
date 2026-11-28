import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedTransaction
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedField
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortTourOccurrences

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Tours
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner StageContract RuleReplay

replay_short_rule enterTour from SlideOneTour.invokeText replacing [
  Paid => FixedPaid,SlideInstall.keepPaid => Invoke.keepPaid,SlideInvoke.transaction => Invoke.transaction,
  Paid.widen => widen]

extract_short_stage loadResult from SlideOneTour.oneV2 using load
extract_short_stage branchSpec from SlideOneTour.oneV2 using branch
extract_short_stage saveLedger from branchSpec using spill

replay_short_rule oneTour from SlideOneTour.oneV2 replacing [Paid => FixedPaid] := by
  intro m d k total o t l B fuel n U s top cost space hit child
  have hi : 257 < loopFp l := by unfold loopFp; short_layout l
  have last := FixedPaid.mk (loadResult o t l B fuel n U s top cost space hit child.spec) (fixed := by
    intro u pre
    exact ((readFieldFixed (loopFp l) 12 216 hi).seq (FixedPiece.skip _)).toSource u ((scalar_holds ..).mp pre.1.1))
  let input (b : Bool) (u : Memory) := SlideFuel.state (view l B fuel top) U s n u ∧ u 9=(b.toNat:ℤ)
  have arm (b : Bool) : sourceFixed (SlideVisitV2.oneTourText t) (input b) := by
    have first := FixedPaid.mk (saveLedger o t l B fuel n U s top cost space hit child.spec b) (fixed := fun u h =>
      (writeFieldFixed (loopFp l) 12 216 hi).toSource u ((scalar_holds ..).mp h.1.1.1.1))
    have body := enterTour o (SlideVisitV2.tourText t) l B fuel n U s b top cost space hit child
    exact (first.seq (body.seq last)).fixed
  refine ⟨(SlideOneTour.oneV2 o t l B fuel n U s top cost space hit child.spec),?_⟩
  intro u h
  rcases h.2 with no|yes
  · exact arm false u ⟨h.1,no⟩
  · exact arm true u ⟨h.1,yes⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Tours
