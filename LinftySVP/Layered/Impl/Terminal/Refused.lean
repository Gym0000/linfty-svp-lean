import LinftySVP.Layered.Impl.Terminal.BudgetInvoke
import LinftySVP.Layered.Impl.Terminal.Stop

/-! The complete paid refusal inside a nonempty scan. The skipped C2 arm
is the installed arm of this image; the preserved incumbent comes from the
work-check caller's saved buffer. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit Compose

def updateArm (s : Image) : Text :=
  .seq (s.part .terminalReport) (Image.whenLive (s.invoke .reportUpdate (s.part .candidate)))

def guardCost := Leaf.prepareCost+3+((enterOps+24+leaveOps)+(Leaf.receiveCost+20))

end LinftySVP.Layered.Main.Impl.Terminal
