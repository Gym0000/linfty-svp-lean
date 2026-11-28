import LinftySVP.Layered.Impl.ReduceBasis.TopPublicPlan
import LinftySVP.Layered.Impl.ReduceBasis.TopPublicGlue

/-! The entry phase is now discharged in the public window. What remains of
the resource row is one public phase per round, priced by that round's model
work, and the last cut-0 pass, priced by the final arithmetic charge. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

theorem enterSteps_eq : enterSteps=145 := rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top

namespace LinftySVP.Layered.Main.Impl.ReduceBasis
open Algorithm Structured Kit C5 Assembly

end LinftySVP.Layered.Main.Impl.ReduceBasis
