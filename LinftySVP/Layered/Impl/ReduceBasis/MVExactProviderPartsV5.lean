import LinftySVP.Layered.Impl.ReduceBasis.MVExactLargeVisitV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactWindowStagesV5
import LinftySVP.Layered.Impl.ReduceBasis.ShortPagePackage

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory

/-- Both uses of an iteration refer to the same placed execution and charge.
No field assumes a whole prefix or a complete provider return. -/
structure VisitRunsAt {m d} (p : ℕ) (B : Mat m d) (r : Reservations) (fee : ℕ → ℕ) : Prop where
  iteration : ∀ j<d, ∀ w, (r.budget p B).fits w →
    Top.PFrag w visitText (prefixArea (p+2*m*d) (r.layout p B)).cells
      (iterationInput p B d j) (iterationInput p B d (j+1)) (fee j)
  debit : visitFeeTotal B fee

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
