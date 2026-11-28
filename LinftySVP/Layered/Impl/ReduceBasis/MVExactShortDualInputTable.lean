import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerHeaders

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.DualInput
open Algorithm Structured Kit ArrayKernel C5 SlideMemory PointerChart

def inputRow := fieldRow [⟨0,0,.nonneg⟩,⟨1,0,.nonneg⟩,⟨2,0,.address⟩,⟨11,0,.scratch⟩,⟨18,0,.scratch⟩]
private def text := seqs SlideDualMove.beforeTexts
private def tree : PointerChart.Tree := eval% (PointerChart.candidate text inputRow)
private theorem pass : VisitAccess.verifyRows (borrowedAt tree.read) 0 (fragment ctl (lowered text) 0)=true := by
  decide +kernel

theorem checked {fp : ℕ} {u v w k} (high : 257 < fp) (input : Row.Holds fp inputRow u) (st : Steps w text u v k) :
    PlacedFixed text u k :=
  borrowedFixed (T := tree.read) high (by decide +kernel) pass (show Row.Holds fp (tree.read 0) u from input) st

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.DualInput
