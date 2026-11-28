import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortStageContract
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedPaid
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSlideFront

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Call
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner StageContract PointerChart

extract_short_stage loopSpec from SlideVisitV2.inner using loop
extract_short_stage loopHead from SlideInner.wrapCountedV2 using first
extract_short_stage loopBody from SlideInner.wrapCountedV2 using actual
extract_short_stage loopTail from SlideInner.wrapCountedV2 using last

private def bindings : List (ℕ × ℕ) := [(0,0),(1,1),(2,2),(3,10),(5,5),(9,18),(10,10)]
private def wires : List SlideInvoke.Wire :=
  (bindings++SlideInvoke.historyBindings).map fun (i,j) => ⟨i,j,0⟩
def loopMarshal := seqs (SlideInvoke.transferTexts wires)
private def start : Row := [(3,PointerChart.frame 0),(268,⟨.scratch,.any,false⟩)]
private def tree : PointerChart.Tree := eval% (let a := inferBorrowed (fragment ctl (lowered loopMarshal) 0) start; PointerChart.pack a a.size.size 0 1)
private theorem valid : VisitAccess.verifyRows (borrowedAt tree.read) 0 (fragment ctl (lowered loopMarshal) 0)=true := by
  decide +kernel

theorem loopMarshalFixed {fp cp : ℕ} {w u z j} (hi : 257 < fp) (room : fp+96 ≤ cp)
    (base : u 3=(fp:ℤ)) (cursor : u (fp+11)=(cp:ℤ)) (st : Steps w loopMarshal u z j) :
    PlacedFixed loopMarshal u j := by
  apply borrowedFixed (T := tree.read) hi (by decide +kernel) valid _ st
  exact registerFieldRow (floor := .scratch) hi (by decide) base cursor (by change (fp:ℤ)+96≤cp; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Call
