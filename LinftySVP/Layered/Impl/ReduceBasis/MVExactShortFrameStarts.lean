import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerHeaders

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Starts
open Algorithm Structured Kit ArrayKernel SlideMemory PointerChart

private theorem entry {fp : ℕ} {u : Memory} (hi : 257 < fp) (base : u 3=(fp:ℤ)) :
    Row.Holds fp (fieldRow []) u := by
  apply fieldRowHolds hi []
  · exact ⟨(scalar_holds ..).mpr base,trivial⟩
  · simp

private def tourText := seqs (SlideCalls.enterNested::SlideTourFrame.allocs.map SlideFrame.Action.text)
private def tourTree : PointerChart.Tree := eval% (PointerChart.candidate tourText (fieldRow []))
theorem tour {fp : ℕ} {u v w j} (hi : 257 < fp) (base : u 3=(fp:ℤ))
    (st : Steps w tourText u v j) : PlacedFixed tourText u j :=
  borrowedFixed (T := tourTree.read) hi (by decide +kernel) (by decide +kernel)
    (show Row.Holds fp (tourTree.read 0) u from entry hi base) st

private def moveText := seqs (SlideCalls.enterNested::SlideMove.allocs.map SlideFrame.Action.text)
private def moveTree : PointerChart.Tree := eval% (PointerChart.candidate moveText (fieldRow []))
theorem move {fp : ℕ} {u v w j} (hi : 257 < fp) (base : u 3=(fp:ℤ))
    (st : Steps w moveText u v j) : PlacedFixed moveText u j :=
  borrowedFixed (T := moveTree.read) hi (by decide +kernel) (by decide +kernel)
    (show Row.Holds fp (moveTree.read 0) u from entry hi base) st

private def dualText := seqs (SlideCalls.enterNested::SlideDualMove.allocs.map SlideFrame.Action.text)
private def dualTree : PointerChart.Tree := eval% (PointerChart.candidate dualText (fieldRow []))
theorem dual {fp : ℕ} {u v w j} (hi : 257 < fp) (base : u 3=(fp:ℤ))
    (st : Steps w dualText u v j) : PlacedFixed dualText u j :=
  borrowedFixed (T := dualTree.read) hi (by decide +kernel) (by decide +kernel)
    (show Row.Holds fp (dualTree.read 0) u from entry hi base) st

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Starts
