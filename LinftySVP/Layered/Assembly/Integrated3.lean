import LinftySVP.Layered.Assembly.Certificates
import LinftySVP.Layered.Main.Theorem
import LinftySVP.Layered.Proofs.CubeMinkowski
import LinftySVP.Layered.Proofs.Banaszczyk.Transference
import LinftySVP.Layered.Proofs.BoxPeriodization.Theorem
import LinftySVP.Layered.Proofs.PrimeLoss
import LinftySVP.Layered.Proofs.SuperlatticeLoss
import LinftySVP.Layered.Proofs.MidpointLoss
import LinftySVP.Layered.Proofs.ExtractionLoss
import LinftySVP.Layered.Proofs.ListLoss
import LinftySVP.Layered.Proofs.WorkLoss
import LinftySVP.Layered.Proofs.FiniteRandomLoss
import LinftySVP.Layered.Proofs.QuotientUniform
import LinftySVP.Layered.Proofs.LeafMoments
import LinftySVP.Layered.Proofs.MergeMoments
import LinftySVP.Layered.Proofs.CappedTree
import LinftySVP.Layered.Proofs.Cover
import LinftySVP.Layered.Proofs.PrimeGammaCost
import LinftySVP.Layered.Proofs.GridCost
import LinftySVP.Layered.Proofs.TreeCost
import LinftySVP.Layered.Proofs.TerminalCost
import LinftySVP.Layered.Proofs.C5.Cost
import LinftySVP.Layered.Proofs.C14.Cost
import LinftySVP.Layered.Impl.Basic.Fragments
import LinftySVP.Layered.Impl.Merge.Round2
import LinftySVP.Layered.Impl.Parameters
import LinftySVP.Layered.Assembly.Rows
import LinftySVP.Layered.Impl.Grid.MatrixPrice
import LinftySVP.Layered.Impl.Dispatch

/-! The conditional assembly with C1 parameters, C6 grid, and C14 dispatch supplied. -/

noncomputable section
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit

-- The root and offset calls need the C6 contract before constructing the table.
open private Impl.Grid.contract_of_price from LinftySVP.Layered.Impl.Grid.Contract

/-- Text slots still supplied by the caller. -/
structure PendingCode₃ where
  reduceBasis : Text
  leafPropose : Text

def PendingCode₃.toPendingCode (pc₃ : PendingCode₃) : PendingCode where
  parameters := Parameters.code
  reduceBasis := pc₃.reduceBasis
  leafPropose := pc₃.leafPropose
  prepareSmallSolver := Dispatch.code.prepareSmallSolver
  receiveSmallSolver := Dispatch.code.receiveSmallSolver
  prepareLargeSolver := Dispatch.code.prepareLargeSolver
  receiveLargeSolver := Dispatch.code.receiveLargeSolver

private theorem gridLocal (s : Image) (part : s.part .grid = Impl.Grid.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (spec : ReductionSpec r) :
    Local s .grid (Impl.Grid.certificate s part) r sm := by
  apply installLocal (s := s) (i := .grid) part (Impl.Grid.localCertificate s)
  intro a w q hc L _
  exact Impl.Grid.contract_of_price sm (@spec) (Impl.Grid.matrixPrice r)
    a w q hc.1.2.1 hc.1.2.2 L (Impl.Grid.evidence s r sm a w q hc)

end LinftySVP.Layered.Main.Assembly
