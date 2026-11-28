import LinftySVP.Layered.Enumeration.Assembly.Exports
import LinftySVP.Layered.Enumeration.Impl.Amplify.Code
import LinftySVP.Layered.Impl.Basic.Start

/-! Concrete RAM texts and callback requirement for the enumeration `basicCollect` row.
At `scalesStart` we shrink the caller packet header and break by 6 so that `seeded a`
is parked at `w.ptr` (matching legacy `Main.Image.CallAt`) while the 6-word descriptor
`p.handle a` remains in the first six cells of the spill page. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Basic

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit

/-! ## Loop framing: `scalesStart`, `scaleNext`, `scalesEnd` -/

def shrinkOps : Ops :=
  [.const 10 6, .load 11 0, .sub 11 11 10, .store 0 11,
   .load 11 1, .sub 11 11 10, .store 1 11]

def tailA6 : Ops :=
  [.const 10 1, .const 9 7, .load 11 0, .add 12 0 11, .add 12 12 9, .store 12 64]

def startTail6 : Text :=
  .seq (Layered.block tailA6)
    (.seq (Layered.block Main.Impl.Basic.tailD)
      (.seq (Layered.block Main.Impl.Basic.tailB)
        (.seq (Layered.block Main.Impl.Basic.tailC) Main.Impl.Leaf.Copy.code)))

def scalesStart : Text :=
  .seq (Layered.block shrinkOps) (.seq Main.Impl.Basic.startCompute startTail6)

def nextOps6 : Ops :=
  [.const 10 1, .const 9 7, .load 11 0, .add 12 0 11, .add 12 12 9,
   .add 13 12 10, .load 14 13, .sub 14 14 10, .store 13 14,
   .add 13 13 10, .load 15 13, .const 21 2, .add 15 15 21, .store 13 15,
   .add 13 13 10, .const 22 0, .store 13 22, .add 4 14 22]

def scaleNext : Text := Layered.block nextOps6

def scalesEnd : Text := Amplify.returnHandle 0

/-! ## Call preparation for the six search sites and `.terminal` -/

def headA6 : Ops :=
  [.const 10 1, .const 37 6, .load 11 0, .add 36 0 11, .add 36 36 10,
   .add 12 36 37, .load 7 12, .const 8 0, .add 13 7 10]

def prepHead6 : Text :=
  .seq (Layered.block headA6)
    (.seq (Layered.block Main.Impl.Basic.headB)
      (.seq (Layered.block Main.Impl.Basic.headC) (Layered.block Main.Impl.Basic.headD)))

inductive ESrc
  | basis | scale | log | zero | depth | grid | offset | best | handle
  deriving DecidableEq

def ESrc.regs : ESrc → Fin 256 × Fin 256
  | .basis => (21, 24)
  | .scale => (25, 14)
  | .log => (27, 26)
  | .zero => (28, 10)
  | .depth => (29, 10)
  | .grid => (27, 30)
  | .offset => (31, 32)
  | .best => (33, 32)
  | .handle => (36, 37)

def prepCode6 (xs : List ESrc) : Text :=
  .seq prepHead6 (.seq (Main.Impl.Basic.emit (xs.map ESrc.regs)) (Layered.block Main.Impl.Basic.prepTail))

def searchSrcs : SearchSite → List ESrc
  | .prime => [.basis, .scale]
  | .gamma => [.basis, .log]
  | .preprocess => [.basis, .scale, .log]
  | .root => [.zero, .basis, .log, .scale]
  | .firstTree | .secondTree => [.basis, .grid, .depth, .offset]
  | .reportBudget => []

def terminalSrcs : List ESrc := [.basis, .log, .best, .handle]

def searchPrepare (k : SearchSite) : Text := prepCode6 (searchSrcs k)

def prepareTerminal : Text := prepCode6 terminalSrcs

/-! ## Call reception for the six search sites and `.terminal` -/

def recvA6 : Ops :=
  [.const 10 1, .const 37 7, .load 11 0, .add 12 0 11, .add 12 12 37,
   .load 7 12, .add 13 7 10, .load 14 7, .sub 14 14 10, .add 16 13 10, .const 8 0, .add 18 14 8]

inductive EMode
  | over | append | best
  deriving DecidableEq

def EMode.dst : EMode → Ops
  | .over => [.add 17 24 8]
  | .append => [.add 17 24 26]
  | .best => [.add 17 22 8, .add 18 23 8]

def EMode.tail : EMode → Ops
  | .over => [.store 25 14]
  | .append => [.add 27 26 14, .store 25 27]
  | .best => []

def recvCore6 (md : EMode) : Text :=
  .seq (Layered.block recvA6)
    (.seq (Layered.block Main.Impl.Basic.recvB)
      (.seq (Layered.block Main.Impl.Basic.flagOps)
        (.seq (Layered.block md.dst) Main.Impl.Leaf.Copy.code)))

def recvCode6 (md : EMode) : Text :=
  .seq (recvCore6 md) (Layered.block md.tail)

def searchMode : SearchSite → EMode
  | .firstTree | .secondTree => .append
  | _ => .over

def searchReceive (k : SearchSite) : Text := recvCode6 (searchMode k)

def receiveTerminal : Text := recvCode6 .best

/-! ## Owned code bundle and callback budget need -/

def basicCode : BasicCode where
  start := scalesStart
  next := scaleNext
  finish := scalesEnd
  prepareTerminal := prepareTerminal
  receiveTerminal := receiveTerminal
  searchPrepare := searchPrepare
  searchReceive := searchReceive

/-- Covers outer `scalesStart`/`scalesEnd` (`34*S + 21*n + 211`) and per-scale control (`39`). -/
def basicNeed : Need := fun _ => ⟨299, 1⟩

end LinftySVP.Layered.Enumeration.Impl.Basic
