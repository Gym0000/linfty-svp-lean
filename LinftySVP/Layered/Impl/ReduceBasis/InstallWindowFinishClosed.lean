import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinish
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishPlacement
import LinftySVP.Layered.Impl.ReduceBasis.InstallFeeA
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Install

/-! The installed suffix and its public caller, including a zero-column LLL tail. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow

theorem installLLL : InstallLLL := by
  intro a A reach j fp hf w fit
  obtain ⟨hp,room,fuel,_,_,wide,_⟩ := tail_parameters reach j fp hf w fit
  exact Kern3.installLLLRegsP w reach j _ hp (max_le room fuel) wide

theorem finishSafety4 : FinishSafety4 := finishSafety4_of_lll installLLL

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top

theorem installWindowRuns4 : InstallWindowRuns4 :=
  installWindowRuns4_of_finishSafety InstallWindow.finishSafety4

/-- The install field of C5Remaining at the selected coefficient of every reachable round. -/
theorem installRules4 : InstallRules := installRules_of_windowRuns installWindowRuns4

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
