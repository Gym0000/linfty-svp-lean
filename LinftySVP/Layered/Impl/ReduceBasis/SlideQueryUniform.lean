import LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowFrame
import LinftySVP.Layered.Impl.ReduceBasis.SlideRecordBudget

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open ArrayAudit (facts)

def Readback {m d} (o : Oracle) (B : Mat m d) (rp dst p : ℕ) (u : Memory) :=
  let child := o B
  let q := C5.query o B
  SlideOracle.decode u d=q ∧ u 218=(q.work : ℤ) ∧ u 146=(dst : ℤ) ∧
  SlideDurable.Header B rp p dst child.work u ∧ u 249=(rp : ℤ) ∧ u 250=1 ∧
  MV.Ledger u q.localOps q.peak ∧ SlideInstall.Data child.out dst u ∧ SlideArray.Basis u p B


end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
