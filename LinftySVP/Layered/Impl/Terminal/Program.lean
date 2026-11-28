import LinftySVP.Layered.Impl.Terminal.Next
import LinftySVP.Layered.Impl.Terminal.Rows
import LinftySVP.Layered.Impl.Terminal.Empty

/-! The five fixed terminal parts and the two caller-owned wrappers.
The image contributes the actual two callee bodies and enter/leave texts. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit

namespace Machine

/-- Only the very first query sees a loop flag greater than one. The
original-input flag is 2*n*(l+r); subsequent live flags are exactly one. -/
def query : Text := seqs [
  block (restore ++ [.sub 120 4 one]),
  .ifPos 120 startWork (seqs [
    block (loadSlot 7 Slot.child ++ loadSlot 9 Slot.remaining ++ loadSlot 120 Slot.phase ++ [.sub 121 120 one]),
    .ifPos 121 (block (loadSlot 10 Slot.fee)) (block (loadSlot 10 Slot.cost))])]

/-- The template prefix [1] ++ wordsB B is persistent. Its mutable fields
are the current incumbent (updated on a C2 return) and this report's proposal. -/
def reportOps : Ops :=
  loadSlot 100 Slot.leftPair ++ loadSlot 101 Slot.rightPair ++ loadSlot 123 Slot.best ++
  loadSlot 124 Slot.stride ++ loadSlot 103 Slot.dim ++ loadSlot 16 Slot.template ++ loadSlot 7 Slot.child ++
  [.add 102 123 124,.add 18 102 124,.sub 18 18 16,.const 104 1,.const 106 2,.const 3 1,.const 25 0]

def reportPair : Text := .seq (block reportOps) Difference.code

def report : Text := seqs [
  block (restore ++ loadSlot 120 Slot.phase ++ [.sub 121 120 one]),
  .ifPos 121 reportPair (seqs [
    .ifPos 120 (seqs [block (loadSlot 122 Slot.light),.ifPos 122 .skip buildBuckets]) makeDirectory,
    block [.const 25 0,.const 3 0]])]

end Machine

def terminalQuery := Machine.query
def terminalReport := Machine.report
def terminalNext := Machine.next

structure Installed (s : Image) : Prop where
  start : s.part .terminalStart = terminalStart
  query : s.part .terminalQuery = terminalQuery
  report : s.part .terminalReport = terminalReport
  next : s.part .terminalNext = terminalNext
  finish : s.part .terminalEnd = terminalEnd
  prepareBudget : s.prepare .reportBudget = prepareReportBudget
  receiveBudget : s.receive .reportBudget = receiveReportBudget
  prepareUpdate : s.prepare .reportUpdate = prepareReportUpdate
  receiveUpdate : s.receive .reportUpdate = receiveReportUpdate

def code (s : Image) : Text :=
  let guard := Named.Stmt.seq prepareReportBudget
    (.seq (s.call .reportBudget (s.part .guard)) receiveReportBudget)
  let update := Named.Stmt.seq prepareReportUpdate
    (.seq (s.call .reportUpdate (s.part .candidate)) receiveReportUpdate)
  .seq terminalStart (.seq (.whilePos 4 (.seq terminalQuery (.seq guard
    (.seq (Image.whenLive (.seq terminalReport (Image.whenLive update))) terminalNext)))) terminalEnd)

theorem text_eq (s : Image) (installed : Installed s) : s.text .terminal = code s := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := installed
  change Named.Stmt.seq (s.part .terminalStart) _ = _
  simp only [code,Image.invoke,a,b,c,d,e,f,g,h,i]

end LinftySVP.Layered.Main.Impl.Terminal
