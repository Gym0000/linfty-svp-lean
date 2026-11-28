import LinftySVP.Layered.Assembly.Image
import LinftySVP.Layered.Assembly.RowContract
import LinftySVP.Layered.Impl.Basic.Row
import LinftySVP.Layered.Impl.Basic
import LinftySVP.Layered.Impl.Build.Transitions
import LinftySVP.Layered.Impl.Build.CallCeiling
import LinftySVP.Layered.Impl.Build.WriteCoordinate
import LinftySVP.Layered.Impl.Build.Quotient
import LinftySVP.Layered.Impl.Build.Row
import LinftySVP.Layered.Impl.Terminal.Component

/-! Single-row contracts used before the complete certificate table exists.
The remaining component interfaces are at the end of this module. -/

noncomputable section
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit Compose

structure SelectedRow (s : Image) (i : Id) where
  row : SlotCert s i
  contract : AtSelected s i row

section Leaves
variable (pc : PendingCode)
local notation "S" => image pc

end Leaves

section Exports
variable (pc : PendingCode)
local notation "S" => image pc

end Exports
end LinftySVP.Layered.Main.Assembly
