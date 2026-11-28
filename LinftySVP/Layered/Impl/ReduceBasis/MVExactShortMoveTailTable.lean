import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortMoveOffsets

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.MoveTail
open Algorithm Structured Kit ArrayKernel PointerChart
set_option maxRecDepth 70000

def inputRow := fieldRow [⟨0,0,.nonneg⟩,⟨1,0,.nonneg⟩,⟨6,0,.nonneg⟩,⟨7,0,.nonneg⟩,⟨2,0,.address⟩,⟨3,0,.address⟩,⟨10,0,.address⟩,⟨11,0,.scratch⟩,⟨20,0,.scratch⟩,⟨21,0,.scratch⟩]
private def tree : PointerChart.Tree := eval% (hintCandidate MoveTail.text inputRow hints)
private theorem pass : VisitAccess.verifyRows (hinted tree.read hints) 0 MoveTail.program=true := by decide +kernel

theorem checked {fp : ℕ} {u z w n} (high : 257 < fp) (fields : Row.Holds fp inputRow u)
    (st : Steps w MoveTail.text u z n) : PlacedFixed MoveTail.text u n :=
  hintedFixed (T := tree.read) high quiet pass (show Row.Holds fp (tree.read 0) u from fields)
    (fun _ _ reach => facts reach) st

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.MoveTail
