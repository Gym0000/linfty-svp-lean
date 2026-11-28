import LinftySVP.Layered.Enumeration.Assembly.Exports
import LinftySVP.Layered.Impl.Leaf.Copy
import LinftySVP.Layered.Impl.Prime.Power

namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Text)
open Main.Impl.Kit (Ops)
open Main.Impl.Terminal.Machine (seqs)

/-- The root packet starts at 258. The descriptor payload starts at 259.
Register 11 holds H, and 12–14 hold the log base, capacity and vector base. -/
def descriptorOps : Ops :=
  [.const 4 2, .const 5 0, .const 6 1, .const 7 3, .const 8 4, .const 9 64,
   .const 10 259, .load 10 10, .const 11 261, .load 11 11,
   .const 12 262, .load 12 12, .const 13 263, .load 13 13, .const 14 264, .load 14 14]

/-- Register 15 is the first physical slot. Registers 21–24 hold the first
live ID, the live count, the vector width and the log stride. -/
def journalOps : Ops :=
  [.add 15 12 8, .load 21 12, .add 22 12 6, .load 22 22, .sub 22 22 21,
   .mul 23 4 10, .mul 24 7 10]

def indexLayoutOps : Ops :=
  [.mul 244 13 24, .add 244 15 244, .add 25 244 9,
   .mul 26 4 13, .add 26 25 26, .add 26 26 9, .add 27 11 4, .mul 27 10 27,
   .add 40 4 5, .add 41 11 5]

def keyBaseOps : Ops :=
  [.add 28 42 5, .mul 29 42 8, .add 40 4 5, .add 41 27 5]

/-- Install the slot frame expected by the published sort. -/
def sortSlotOps : Ops :=
  [.const 240 0, .const 241 1, .const 242 2,
   .const 45 14, .add 45 244 45, .store 45 25,
   .const 45 31, .add 45 244 45, .store 45 26,
   .const 45 30, .add 45 244 45, .store 45 22,
   .sub 46 42 6, .const 45 33, .add 45 244 45, .store 45 46]

def indexStartOps : Ops :=
  [.mul 34 21 24, .add 34 15 34, .add 34 34 23,
   .add 36 25 5, .const 37 0, .add 38 22 5]

def indexRecordStart : Ops :=
  [.add 30 34 5, .add 31 10 5, .const 32 0]

def keyDigitOps : Ops :=
  [.load 33 30, .add 33 33 28, .mul 32 32 29, .add 32 32 33,
   .add 30 30 6, .sub 31 31 6]

def indexRecordEnd : Ops :=
  [.store 36 32, .add 45 36 6, .store 45 37,
   .add 36 36 4, .add 37 37 6, .add 34 34 24, .sub 38 38 6]

def indexRecord : Text :=
  .seq (block indexRecordStart)
    (.seq (.whilePos 31 (block keyDigitOps)) (block indexRecordEnd))

def indexText : Text :=
  seqs [block descriptorOps, block journalOps, block indexLayoutOps,
    Main.Impl.Prime.Prepare.power, block keyBaseOps, Main.Impl.Prime.Prepare.power,
    block sortSlotOps, block indexStartOps, .whilePos 38 indexRecord]

/-- Use the source slot published by the sort. The initial predecessor -1
makes the first nonnegative key take the copying branch. -/
def compactStartOps : Ops :=
  [.const 30 14, .add 30 244 30, .load 30 30, .const 35 (-1),
   .const 36 0, .add 37 14 4, .add 38 22 5]

def readPairOps : Ops :=
  [.load 32 30, .add 33 30 6, .load 33 33, .sub 31 32 35]

def copyCursorOps : Ops :=
  [.add 16 21 33, .mul 16 16 24, .add 16 15 16, .add 17 37 5, .add 18 23 5]

def advanceOutputOps : Ops := [.add 36 36 6, .add 37 37 23]

def emitRow : Text :=
  .seq (block copyCursorOps)
    (.seq Main.Impl.Leaf.Copy.code (block advanceOutputOps))

def compactNextOps : Ops :=
  [.add 30 30 4, .add 35 32 5, .sub 38 38 6]

def compactRecord : Text :=
  .seq (block readPairOps)
    (.seq (.ifPos 31 emitRow .skip) (block compactNextOps))

def compactEndOps : Ops :=
  [.store 14 10, .add 45 14 6, .store 45 36]

def compactText : Text :=
  seqs [block descriptorOps, block journalOps, block compactStartOps,
    .whilePos 38 compactRecord, block compactEndOps]

def prepareWrite : Text := .atom (.add 0 14 5)

def radixCode : RadixCode := ⟨indexText, compactText, prepareWrite⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
