import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortDualOffsets

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.DualTail
open Algorithm Structured Kit ArrayKernel PointerChart
set_option maxRecDepth 70000
set_option maxHeartbeats 26000000

def inputRow := fieldRow [⟨0,0,.nonneg⟩,⟨1,0,.nonneg⟩,⟨2,0,.address⟩,⟨10,0,.address⟩,⟨11,0,.scratch⟩,⟨18,0,.scratch⟩,⟨19,0,.scratch⟩,⟨20,0,.scratch⟩,⟨21,0,.scratch⟩,⟨22,0,.scratch⟩,⟨23,0,.scratch⟩]
private def tree : PointerChart.Tree := eval% (hintCandidate DualTail.text inputRow hints)
private theorem pass : VisitAccess.verifyRows (hinted tree.read hints) 0 DualTail.program=true := by decide +kernel

theorem checked {fp : ℕ} {u z w n} (high : 257 < fp) (fields : Row.Holds fp inputRow u)
    (st : Steps w DualTail.text u z n) : PlacedFixed DualTail.text u n :=
  hintedFixed (T := tree.read) high quiet pass (show Row.Holds fp (tree.read 0) u from fields)
    (fun _ _ reach => facts reach) st

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.DualTail
