import LinftySVP.Layered.Impl.Terminal.BeginGroupRaw
import LinftySVP.Layered.Impl.Terminal.Light

/-! When a light group has no right suffix, the actual light-row code
advances its left cursor without looking up a right ID or issuing a report. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.NoPairs
open Algorithm Structured Kit Directory
open private Machine.lightRow Machine.nextRow Machine.heavyRow Machine.pending from LinftySVP.Layered.Impl.Terminal.Next

def leftOps := Machine.idAt 154 146 140++[.add 157 147 154,.load 157 157]
def leftArm := Machine.seqs [block leftOps,.ifPos 145 Machine.lightRow Machine.heavyRow]
def stepBody : Text := Machine.seqs [.atom (.sub 153 151 140),.ifPos 153 leftArm (.seq (Machine.set 178 0) Machine.beginGroup)]

end LinftySVP.Layered.Main.Impl.Terminal.Termination.NoPairs
