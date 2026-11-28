import LinftySVP.Layered.Assembly.Image
import LinftySVP.Layered.Assembly.RowContract
import LinftySVP.Layered.Impl.Terminal.NonemptyRun

/-! Unconditional C10 termination for the selected assembly image. The
guard and the candidate kernel installed in this image terminate for any
reduction and small solver on the parent port. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal
open Assembly

theorem terminalTerminatesInstalled (s : Image) (own : Installed s) (ad : Adapters.Installed s)
    (guard : s.part .guard=Guard.code) (candidate : s.part .candidate=Candidate.code) :
    SelectedCall s .reportBudget → SelectedCall s .reportUpdate → Component.NonemptyHalts s :=
  fun _ _ => Termination.ScanPacket.nonempty_halts s own ad guard candidate

variable (pc : PendingCode)
local notation "S" => image pc

end LinftySVP.Layered.Main.Impl.Terminal
