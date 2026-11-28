import LinftySVP.Layered.Enumeration.Impl.Terminal.Code

/-! # Terminal texts, second layout: legacy packet on a virtual window

The entry packet is `old.payload ++ handle` in window `w`. `terminalStart`
first copies the six descriptor words to the stash `[w.hi-6, w.hi)` and then
shrinks the header, the break (cell 257) and the window top (cell 2) by six.
From then on memory is exactly a legacy C10 terminal packet in the virtual
window `w' = ⟨w.ptr, w.hi-6, w.width⟩`, so the five legacy machine texts and
both legacy site wrappers run unchanged, and the stash lies outside every
legacy and child footprint. The stash base is always register 2 (`= w'.hi`).

* `prepareUpdate` appends the stash to the legacy update packet (header, break).
* `receiveUpdate` is the legacy receive (copies back only the first `2n` words).
* `terminalEnd` appends the stash to the legacy reply and restores cell 2.

No text depends on a price: the stash address comes from register 2. -/

namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured Main Main.Model Main.Impl.Kit
open Main.Impl.Terminal.Machine

/-- Register 231 := stash base `m 2 - 6`, register 229 := 1. -/
def stashBase : Ops := [.const 229 1, .const 230 6, .sub 231 2 230]

/-- Shrink window top, header and break by six. -/
def shrinkOps : Ops :=
  [.const 230 6, .sub 2 2 230, .load 228 0, .sub 228 228 230, .store 0 228,
   .load 228 1, .sub 228 228 230, .store 1 228]

def terminalStart : Text :=
  seqs [saveHandle, block stashBase, transferHandle false handleRegs, block shrinkOps,
    Main.Impl.Terminal.terminalStart]

/-- Read the six stash words starting at `m 2` into registers 232–237. -/
def fetchOps : Ops := [.const 229 1, .const 230 0, .add 231 2 230]

def fetchStash : Text := .seq (block fetchOps) (transferHandle true handleRegs)

def terminalQuery : Text := Main.Impl.Terminal.terminalQuery
def terminalReport : Text := Main.Impl.Terminal.terminalReport
def terminalNext : Text := Main.Impl.Terminal.terminalNext

def prepareBudget : Text := Main.Impl.Terminal.prepareReportBudget
def receiveBudget : Text := Main.Impl.Terminal.receiveReportBudget

def prepareUpdate : Text :=
  seqs [Main.Impl.Terminal.prepareReportUpdate, fetchStash, appendHandle 7]

def receiveUpdate : Text := Main.Impl.Terminal.receiveReportUpdate

def growOps : Ops := [.const 230 6, .add 2 2 230]

def terminalEnd : Text :=
  seqs [Main.Impl.Terminal.terminalEnd, fetchStash, appendHandle 0, block growOps]

def code : TerminalCode :=
  ⟨terminalStart, terminalQuery, terminalReport, terminalNext, terminalEnd,
    prepareUpdate, receiveUpdate, prepareBudget, receiveBudget⟩

/-- Same explicit callback requirement as the first layout. -/
def need : Need := Terminal.need

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
