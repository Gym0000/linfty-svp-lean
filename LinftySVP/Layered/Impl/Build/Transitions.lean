import LinftySVP.Layered.Impl.Build.ReceiveExit

/-! The residual fixed-code transitions are successful pushes and successful non-root
list deliveries. All stops and root list returns have concrete paths. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open scoped Classical

abbrev Installed (s : Image) := Code.Installed s code

end LinftySVP.Layered.Main.Impl.Build
