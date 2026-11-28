import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTrajectory
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageChildren

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideShort SlideInner

/-- Per-tour safety on the actual sequence of improving tours, including the
last non-improving tour if present. The nested loop controller, register
saves, prefix, final query and return to the outer frame are already covered. -/
def TourResources (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A →
    ∀ (j : Fin a.n), 64 ≤ a.n-j.val → ∀ fp : ℕ, ∀ high : 257<fp,
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let f := bitsOfVolume B k+1
    (∀ q : Query, q ∈ (shortVia (@exactMV) B k).calls → ∀ p : ℕ, 257<p → SlideTopV2.RelativeCall s a p q.basis) →
    ∀ w, (Placements.pageBudget a fp 0).fits w → TourWindows w (@exactMV) B k
      (view l B f (SlideVisitV2.innerTop s l)) (SlideVisitV2.oneTourText s.code) f 1 emptyLedger

theorem body_of_tours {s : SlideOracleV2.Interface (@exactMV)} (visits : TourResources s) : SlideBodyResources s := by
  intro a A reach j large fp high B k l calls
  exact slide_page_of_tours s reach j large fp high (visits a A reach j large fp high calls)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
