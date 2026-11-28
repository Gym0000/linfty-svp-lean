import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitWindowV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFrontAccountV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactPlacedV4
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSpecKernel

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ArrayAudit (facts)
open ConditionBank (code)

/-- A size comparison only concerns the two projections read by Budget.fits. -/
def CoveredBy (a b : Budget) := a.top ≤ b.top ∧ a.width ≤ b.width

theorem CoveredBy.fits {a b : Budget} {w : Window} (h : CoveredBy a b) (fit : b.fits w) : a.fits w :=
  ⟨h.1.trans fit.1,h.2.trans fit.2⟩

def visitFeeTotal {m d} (B : Mat m d) (fee : ℕ → ℕ) :=
  fullFrontCharge B fee ≤ (conditioner B).work+arithmeticFee (width B+zwidth (exactMV B).out)

structure VisitPlacement {m d} (p : ℕ) (B : Mat m d) (r : Reservations) (hp : 257<p) : Prop where
  layout : r.layout p B=visitExit p B d (r.layout p B).top
  boot : (startupArea (p+2*m*d) m d).hi ≤ (r.layout p B).top
  flatRoom : (visitExit p B d (r.layout p B).top).cursor ≤ (r.layout p B).top

theorem visit_separation {m d} (p : ℕ) (B : Mat m d) (top : ℕ) :
    p+2*m*d+96+2*(d*d) ≤ (visitExit p B d top).cursor := by
  let fp := p+2*m*d
  exact ((visitLayouts_ok B fp (min d d) (Nat.min_le_left ..)).cursor).trans (Nat.le_add_right ..)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
