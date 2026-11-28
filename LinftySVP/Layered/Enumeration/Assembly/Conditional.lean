import LinftySVP.Layered.Enumeration.Assembly.Base
import LinftySVP.Layered.Enumeration.Assembly.Exports
import LinftySVP.Layered.Enumeration.Proofs.Resources.Export
import LinftySVP.Layered.Enumeration.Impl.Collect.Complete
import LinftySVP.Layered.Enumeration.Impl.Amplify.Complete
import LinftySVP.Layered.Enumeration.Impl.Small.Row
import LinftySVP.Layered.Enumeration.Impl.Dispatch.Complete
import LinftySVP.Layered.Enumeration.Impl.Radix.Export
import LinftySVP.Layered.Enumeration.Impl.Basic.Export

/-! # All ℓ∞ shortest vectors: the assembly, conditional on the terminal row

Every physical row except terminal is proved, together with the resources contract over
the main theorem's base. `exportsOf t` builds the concrete image; the theorem becomes
unconditional once `terminalExport` is published. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

/-- The concrete exports over `mainBase`, with the terminal row as the only parameter. -/
def exportsOf (t : TerminalExport) : Exports mainBase where
  collect := Impl.Collect.collectExport
  terminal := t
  basic := Impl.Basic.basicExport
  amplify := Impl.Amplify.amplifyExport
  small := Impl.Small.smallExport
  dispatch := Impl.Dispatch.dispatchExport
  radix := Impl.Radix.radixExport
  resources := Resources.resourcesExport mainBase

theorem allShortest_of_terminal (t : TerminalExport) :
    AllShortestSpec (program (exportsOf t).obligations) :=
  (exportsOf t).main_of_exports

end LinftySVP.Layered.Enumeration
