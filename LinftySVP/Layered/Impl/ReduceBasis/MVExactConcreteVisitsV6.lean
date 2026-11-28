import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitDispatchV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitZeroLLLV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReservePackage
import LinftySVP.Layered.Impl.ReduceBasis.MVExactProviderPartsV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def visitRouteFee {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let xs := firstMeters B (conditionPrefix B j).out p (p+2*m*d) (visitNode p B j) (d-j)
  (4+((xs.map Meter.timeBound).sum+29))+15

def visitUntilInstall : Text := .seq (code (seqs projectionParts)) (.seq (code (seqs routeParts))
  (.seq armText (code ConditionProgram.closeChunk)))

/-- This is the state at the installed call, after the actual selected child's
return and its committed record, at the very same physical entry and window. -/
def VisitInstallInput {m d} (w : Window) (p : ℕ) (B : Mat m d) (j : ℕ) (v : Memory) :=
  let fp := p+2*m*d
  let c := visitRecord p B j
  committedChunk fp c (visitLayouts B fp j).chunks v ∧
  (∃ y, visitArmExit p B j y ∧ SameOutside (closeWrites fp c.node) y v) ∧
  ∃ u k, iterationInput p B d j u ∧ Steps w visitUntilInstall u v k

def bookedVisitFee {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  projectionFee B j + visitRouteFee p B j + visitArmFee B j + 25 + 31

/-- Local interfaces for the outstanding parts of one physical iteration.
The unconditional fuel bounds and the empty-column array rule are supplied
to the numerical suffix at the actual committed cursor. -/
structure VisitWindowPieces {m d} (w : Window) (p : ℕ) (B : Mat m d) (j : ℕ) : Prop where
  projection : ExecutesIn w (code (seqs projectionParts)) (iterationInput p B d j)
  route : Top.PFrag w (code (seqs routeParts)) (visitArea p B)
    (afterVisitProjection p B j) (VisitGate p B j) (visitRouteFee p B j)
  branch : VisitBranchShell p B j w
  numerical :
    let q := visitNode p B (j+1)
    let t := SlideInstall.bufferStart (q+96) m (d-j)
    Kern3.requiredTop t (visitInstallTail B j) ≤ w.hi →
    Kern3.requiredTop q (visitLifted B j) ≤ w.hi →
    (d-j=1 → Kern3.BankArrayRule w t (visitInstallTail B j)) →
    ∀ u, VisitInstallInput w p B j u → ∃ v k, Steps w (code (seqs visitNumericalParts)) u v k ∧
      bookedVisitFee p B j+k ≤ visitAllowance B j ∧ SameOutside (visitArea p B) u v ∧ beforeVisitDecrement p B j v

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
