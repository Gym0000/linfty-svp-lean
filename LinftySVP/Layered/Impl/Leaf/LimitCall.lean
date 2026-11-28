import LinftySVP.Layered.Impl.Leaf.Limit

/-! The list guard is run in the frozen child window. The parent's original
packet, live spill prefix and remaining spill cells are framed across it. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.LimitCall

open Algorithm Structured Model Kit
open scoped Classical

variable {a : Input} {w : Window} {p : Request a .leaf}

def invokeCost : ℕ := prepareCost + enterOps + 24 + leaveOps + receiveCost

structure Installed (s : Image) : Prop where
  prepare_eq : s.prepare .leafLimit = leafLimitPrepare
  receive_eq : s.receive .leafLimit = leafLimitReceive

end LinftySVP.Layered.Main.Impl.Leaf.LimitCall
