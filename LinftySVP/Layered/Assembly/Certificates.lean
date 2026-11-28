import LinftySVP.Layered.Assembly.Rows
import LinftySVP.Layered.Proofs.NodeWords
import LinftySVP.Layered.Impl.Amplify
import LinftySVP.Layered.Proofs.ReportWords

/-! Bottom-up assembly. Every site used to obtain a parent row refers only
to the already constructed child row and its installed enter/leave pair. -/

noncomputable section
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit Compose

variable (pc : PendingCode)
local notation "S" => image pc

theorem reductionSpec : ReductionSpec (S).reduction := C5.reductionGeometry_holds S
theorem smallSpec : SmallSpec (S).smallSolver := C14.smallCorrect S

end LinftySVP.Layered.Main.Assembly
