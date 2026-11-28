import LinftySVP.Layered.Impl.Terminal.Buckets

/-! Advance groups, left occurrences and report positions. The next guard
is scheduled before each group setup and each reported ID pair. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Machine
open Algorithm Structured Kit

private def finish (failed : Bool) : Text := block (loadSlot 16 Slot.best ++ loadSlot 18 Slot.stride ++
  [.const 25 (if failed then -5 else 0),.const 4 0])

private def countGroup : Text := seqs [
  block (keyAt 142 146 140 ++ [mov 143 140,.const 144 0,.const 145 1]),
  .whilePos 145 (seqs [block (keyAt 147 146 143 ++ [.sub 147 147 142,.mul 147 147 147]),
    .ifPos 147 (set 145 0) (seqs [block (idAt 148 146 143 ++ [.sub 149 150 148]),
      .ifPos 149 (.atom (.add 144 144 one)) .skip,block [.add 143 143 one,.sub 145 141 143]])]),
  block ([.add 151 140 144,.sub 152 143 140,.sub 153 152 144,.sub 154 152 one,.mul 154 154 154,
    .sub 155 156 154] ++ saveSlot Slot.groupStart 140 ++ saveSlot Slot.leftEnd 151 ++
    saveSlot Slot.groupEnd 143 ++ saveSlot Slot.nextGroup 143),
  .ifPos 155 (block (saveSlot Slot.light one ++ [.mul 154 144 153,.add 154 154 one]))
    (block (saveSlot Slot.light zero ++ [.add 154 152 156,.add 154 154 one])),
  block (loadSlot 157 Slot.fee ++ [.mul 154 154 157] ++ saveSlot Slot.cost 154 ++ saveSlot Slot.phase one ++
    [.const 4 1,.const 25 0])]

def beginGroup : Text := seqs [
  block (loadSlot 140 Slot.nextGroup ++ loadSlot 141 Slot.total ++ loadSlot 146 Slot.records ++
    loadSlot 150 Slot.leftCount ++ loadSlot 156 Slot.pitch ++ [.sub 145 141 140]),
  .ifPos 145 countGroup (finish false)]

private def nextRow : Text := block ([.add 140 140 one] ++ saveSlot Slot.currentLeft 140 ++
  [.mul 141 151 145] ++ saveSlot Slot.position 141)

/-- The light position is an absolute sorted-record index. For the heavy
case the rank is zero-based within the current left occurrence's result row. -/
def startRows : Text := block (loadSlot 140 Slot.groupStart ++ saveSlot Slot.currentLeft 140 ++
  loadSlot 151 Slot.leftEnd ++ loadSlot 145 Slot.light ++ [.mul 141 151 145] ++ saveSlot Slot.position 141)

/-- Mark a real report. Register 154 is a left-side ID, register 155 a
right-side ID in the original right list. -/
private def pending : Text := block (loadSlot 160 Slot.leftRows ++ loadSlot 161 Slot.rightRows ++
  loadSlot 162 Slot.stride ++ [.mul 163 154 162,.add 160 160 163,.mul 163 155 162,.add 161 161 163] ++
  saveSlot Slot.leftPair 160 ++ saveSlot Slot.rightPair 161 ++ saveSlot Slot.phase two ++
  [.const 178 0,.const 4 1,.const 25 0])

private def lightRow : Text := .seq (.atom (.sub 156 152 141)) (.ifPos 156
  (seqs [block (idAt 155 146 141 ++ [.add 159 147 155,.load 159 159,.sub 155 155 150,
    mov 160 157,.const 161 0,.add 162 159 160]),
    .whilePos 162 (block [.emod 163 159 two,.emod 164 160 two,.mul 163 163 164,.add 161 161 163,
      .ediv 159 159 two,.ediv 160 160 two,.add 162 159 160]),
    .ifPos 161 (block ([.add 141 141 one] ++ saveSlot Slot.position 141)) pending])
  nextRow)

/-- Lookup uses the leaf ID array, so equal coordinates from different
right occurrences retain distinct addresses. -/
private def heavyRow : Text := seqs [
  block (loadSlot 158 Slot.pitch ++ [.sub 159 158 one,.sub 159 159 157] ++
    loadSlot 103 Slot.dim ++ [.mul 160 103 158,.add 160 160 159] ++ loadSlot 161 Slot.counts ++
    [.add 161 161 160,.load 161 161,.sub 162 161 141]),
  .ifPos 162 (seqs [block (loadSlot 107 Slot.links ++ [.mul 160 160 three,.add 107 107 160,
    mov 108 141,.const 104 1,.const 106 2]),Heavy.code,.atom (mov 155 109),pending]) nextRow]

def seek : Text := seqs [
  block (loadSlot 140 Slot.currentLeft ++ loadSlot 141 Slot.position ++ loadSlot 145 Slot.light ++
    loadSlot 146 Slot.records ++ loadSlot 147 Slot.masks ++ loadSlot 150 Slot.leftCount ++
    loadSlot 151 Slot.leftEnd ++ loadSlot 152 Slot.groupEnd ++ [.const 178 1]),
  .whilePos 178 (seqs [.atom (.sub 153 151 140),
    .ifPos 153 (seqs [block (idAt 154 146 140 ++ [.add 157 147 154,.load 157 157]),
      .ifPos 145 lightRow heavyRow])
      (.seq (set 178 0) beginGroup)])]

def liveNext : Text := seqs [
  block (restore ++ loadSlot 120 Slot.phase ++ [.sub 121 120 one]),
  .ifPos 121 (seqs [block (loadSlot 141 Slot.position ++ [.add 141 141 one] ++ saveSlot Slot.position 141),seek])
    (.ifPos 120 (.seq startRows seek) beginGroup)]

def stopTest : Ops := [.const 8 0,.sub 120 8 25]

def next : Text := .seq (block stopTest) (.ifPos 120 (set 4 0) liveNext)

end LinftySVP.Layered.Main.Impl.Terminal.Machine
