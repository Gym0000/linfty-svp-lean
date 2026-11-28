import LinftySVP.Layered.Impl.Terminal.Children
import LinftySVP.Layered.Impl.Build.Bounded

/-! A single fuel bound for the installed budget call, including both parent
wrappers. It applies even when the parked cells or old registers are arbitrary. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit Compose

def budgetText := Children.concreteInvoke .reportBudget prepareReportBudget Guard.code receiveReportBudget

theorem budget_text (s : Image) (own : Installed s) (ad : Adapters.Installed s)
    (g : s.part .guard = Guard.code) : s.invoke .reportBudget (s.part .guard) = budgetText := by
  simp only [Image.invoke, Image.call, own.prepareBudget, own.receiveBudget, ad.enter_eq, ad.leave_eq, g,
    budgetText, Children.concreteInvoke]

end LinftySVP.Layered.Main.Impl.Terminal.Termination
