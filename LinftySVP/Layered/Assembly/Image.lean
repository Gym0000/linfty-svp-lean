import LinftySVP.Layered.Impl.Parse
import LinftySVP.Layered.Impl.Candidate
import LinftySVP.Layered.Impl.Prime
import LinftySVP.Layered.Impl.Gamma.Complete
import LinftySVP.Layered.Impl.Grid.Program
import LinftySVP.Layered.Impl.Guard
import LinftySVP.Layered.Impl.Write
import LinftySVP.Layered.Impl.ExactSmall.Component
import LinftySVP.Layered.Impl.Preprocess
import LinftySVP.Layered.Impl.Leaf
import LinftySVP.Layered.Impl.Merge.Machine
import LinftySVP.Layered.Impl.Build.Transitions
import LinftySVP.Layered.Impl.Terminal.Program
import LinftySVP.Layered.Impl.Basic.Parts
import LinftySVP.Layered.Impl.Basic.Start
import LinftySVP.Layered.Impl.Amplify.Code
import LinftySVP.Layered.Impl.Adapters
import LinftySVP.Layered.Proofs.C5.Geometry
import LinftySVP.Layered.Proofs.C14.Solver

/-! The published instruction texts, indexed by their frozen slot. Only
caller-owned slots without a published complete text are parameters. -/

noncomputable section
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Impl

structure PendingCode where
  parameters : Text
  reduceBasis : Text
  leafPropose : Text
  prepareSmallSolver : Text
  receiveSmallSolver : Text
  prepareLargeSolver : Text
  receiveLargeSolver : Text

def parts (pc : PendingCode) : Part → Text
  | .parse => Parse.code
  | .parameters => pc.parameters
  | .candidate => Candidate.code
  | .prime => Prime.code
  | .gamma => Impl.Gamma.code
  | .grid => Impl.Grid.code
  | .guard => Guard.code
  | .write => Write.code
  | .reduceBasis => pc.reduceBasis
  | .exactSmall => ExactSmall.code
  | .checkBasis => Preprocess.checkBasis
  | .checkRadius => Preprocess.checkRadius
  | .leafStart => Leaf.leafStart
  | .leafPropose => pc.leafPropose
  | .leafNext => Leaf.leafNext
  | .leafEnd => Leaf.leafEnd
  | .mergeStart => Merge.mergeStart
  | .mergeQuery => Merge.mergeQuery
  | .mergeTest => Merge.mergeTest
  | .mergeNext => Merge.mergeNext
  | .mergeEnd => Merge.mergeEnd
  | .treeStart => Build.treeStart
  | .treeAction => Build.treeAction
  | .treeNext => Build.treeNext
  | .treeEnd => Build.treeEnd
  | .terminalStart => Terminal.terminalStart
  | .terminalQuery => Terminal.terminalQuery
  | .terminalReport => Terminal.terminalReport
  | .terminalNext => Terminal.terminalNext
  | .terminalEnd => Terminal.terminalEnd
  | .scalesStart => Basic.scalesStart
  | .scaleNext => Basic.scaleNext
  | .scalesEnd => Basic.scalesEnd
  | .roundsStart => Amplify.roundsStart
  | .roundNext => Amplify.roundNext
  | .roundsEnd => Amplify.roundsEnd

def prepare (pc : PendingCode) : Site → Text
  | .reduction => Preprocess.prepare
  | .smallSolver => pc.prepareSmallSolver
  | .largeSolver => pc.prepareLargeSolver
  | .leafLimit => Leaf.leafLimitPrepare
  | .mergeBudget => Merge.prepareMergeBudget
  | .mergeLimit => Merge.prepareMergeLimit
  | .reportBudget => Terminal.prepareReportBudget
  | .reportUpdate => Terminal.prepareReportUpdate
  | .offset => Build.offsetPrepare
  | .leaf => Build.leafPrepare
  | .merge => Build.mergePrepare
  | .prime => Basic.prepareText .prime
  | .gamma => Basic.prepareText .gamma
  | .preprocess => Basic.prepareText .preprocess
  | .root => Basic.prepareText .root
  | .firstTree => Basic.prepareText .firstTree
  | .secondTree => Basic.prepareText .secondTree
  | .terminal => Basic.prepareText .terminal
  | .round => Amplify.prepRound
  | .roundUpdate => Amplify.prepUpdate

def receive (pc : PendingCode) : Site → Text
  | .reduction => Preprocess.receive
  | .smallSolver => pc.receiveSmallSolver
  | .largeSolver => pc.receiveLargeSolver
  | .leafLimit => Leaf.leafLimitReceive
  | .mergeBudget => Merge.receiveMergeBudget
  | .mergeLimit => Merge.receiveMergeLimit
  | .reportBudget => Terminal.receiveReportBudget
  | .reportUpdate => Terminal.receiveReportUpdate
  | .offset => Build.offsetReceive
  | .leaf => Build.leafReceive
  | .merge => Build.mergeReceive
  | .prime => Basic.receiveText .prime
  | .gamma => Basic.receiveText .gamma
  | .preprocess => Basic.receiveText .preprocess
  | .root => Basic.receiveText .root
  | .firstTree => Basic.receiveText .firstTree
  | .secondTree => Basic.receiveText .secondTree
  | .terminal => Basic.receiveText .terminal
  | .round => .skip
  | .roundUpdate => .skip

/-- All seven loss theorems are uniform in the image. Dimension one uses
the proved rank-one branch and dimension two already uses the large solver. -/
def cutoff : CutoffLiteral := CutoffLiteral.ofNat 2

def image (pc : PendingCode) : Image := C5.withReduction {
  reduction := C5.reduction
  cutoff := cutoff
  smallSolver := C14.smallSolver cutoff.value
  part := parts pc
  prepare := prepare pc
  receive := receive pc
  enter := Adapters.enter
  leave := Adapters.leave }

theorem cutoff_value (pc : PendingCode) : (image pc).cutoff.value = 2 :=
  CutoffLiteral.value_ofNat 2

end LinftySVP.Layered.Main.Assembly
