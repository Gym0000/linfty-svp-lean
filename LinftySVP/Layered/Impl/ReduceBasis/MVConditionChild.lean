import LinftySVP.Layered.Impl.ReduceBasis.MVChildText

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionProgram
open Algorithm Structured Kit ArrayKernel C5
open SlideWorkspace (get put set move addSlot mulSlot twoWords offset)

def left : ℕ := 54
def activeRank : ℕ := 55
def firstChunk : ℕ := 56
def lastChunk : ℕ := 57
def totalCount : ℕ := 58
def chunk : ℕ := 59
def child : ℕ := 60
def childBasis : ℕ := 61
def childChange : ℕ := 62
def childCoeff : ℕ := 63
def childOut : ℕ := 64
def childDesc : ℕ := 65
def childData : ℕ := 66
def childWork : ℕ := 67
def slots : ℕ := 68
def rounds : ℕ := 69
def squareWords : ℕ := 70
def sizeTmp : ℕ := 71
def threeSlot : ℕ := 72
def fiveSlot : ℕ := 74
def chunkCount : ℕ := 75
def directory : ℕ := 76
def dstCursor : ℕ := 77
def nextChunk : ℕ := 78

def peek (off : ℕ) (dst : R) : Text := block [.const 155 off,.add 155 151 155,.load dst 155]
def poke := SlideCalls.toChild
def fieldTo (off source : ℕ) : Text := .seq (get source 152) (poke off 152)

def halfRank : Text := seqs [get activeRank 152,block [.const 153 1,.add 152 152 153,.const 153 2,.ediv 152 152 153],
  put SlideCalls.k 152]

/-- Space for a canonical shortVia child. At k=ceil(r/2) a tour makes three
queries, the maximum query rank is r, and the shortVia final query adds one. -/
def canonicalLayout : Text := seqs [
  SlideMatrices.volume SlideCalls.rows activeRank 20 SlideCalls.k rounds sizeTmp,
  mulSlot slots rounds threeSlot,offset slots slots 1,offset child SlideCalls.cursor 7,offset childBasis child SlideCalls.frameWords,
  twoWords sizeTmp SlideCalls.rows activeRank,addSlot childChange childBasis sizeTmp,twoWords squareWords activeRank activeRank,
  addSlot childCoeff childChange squareWords,addSlot childOut childCoeff activeRank,addSlot childDesc childOut squareWords,
  mulSlot sizeTmp fiveSlot slots,addSlot childData childDesc sizeTmp,
  twoWords sizeTmp SlideCalls.rows activeRank,addSlot sizeTmp sizeTmp activeRank,mulSlot sizeTmp slots sizeTmp,
  addSlot childWork childData sizeTmp]

def park : Text := seqs [get SlideCalls.cursor 151,poke 0 3,poke 1 4,poke 2 5,poke 3 6,poke 4 7,poke 5 8,poke 6 9]
def prepareChild : Text := seqs [
  SlideMatrices.copyMat SlideCalls.rows activeRank 20 childBasis,get child 151,
  fieldTo 0 SlideCalls.rows,fieldTo 1 activeRank,fieldTo 2 childBasis,fieldTo 3 childChange,fieldTo 4 childCoeff,
  fieldTo 5 SlideCalls.k,fieldTo 6 SlideCalls.zeroSlot,fieldTo 7 SlideCalls.zeroSlot,fieldTo 8 SlideCalls.zeroSlot,fieldTo 9 SlideCalls.zeroSlot,
  fieldTo 10 childOut,fieldTo 11 childWork,fieldTo 14 childDesc,fieldTo 15 childData,fieldTo 16 SlideCalls.zeroSlot,
  park,get child 3]

def receiveChild : Text := seqs [
  get 12 216,get 13 217,get 10 230,get 16 232,block [.const 150 7,.sub 151 3 150,.load 3 151],
  peek 1 4,peek 2 5,peek 3 6,peek 4 7,peek 5 8,peek 6 9,put 21 230,put chunkCount 232,
  SlideWorkspace.collect SlideCalls.localOps SlideCalls.peak,move directory childDesc,move SlideCalls.cursor childWork]

def longCall (t : Text) : Text := seqs [canonicalLayout,prepareChild,ChildText.short t,receiveChild]

def shortCall (t : Text) : Text := seqs [move directory SlideCalls.cursor,move SlideCalls.descriptor SlideCalls.cursor,offset SlideCalls.data SlideCalls.cursor 5,
  twoWords sizeTmp SlideCalls.rows activeRank,addSlot sizeTmp sizeTmp activeRank,addSlot SlideCalls.cursor SlideCalls.data sizeTmp,set SlideCalls.count 0,
  ChildText.ask t SlideCalls.rows activeRank 20 21,move chunkCount SlideCalls.count]

theorem half_slots {m r} (D : Mat m r) :
    SlidePort.Entry.shortVia.slots (Mapped.shortArgs D)=3*SlideHistory.rounds D (half r)+1 ∧
      SlidePort.Entry.shortVia.maxRank (Mapped.shortArgs D)=r := by
  have h : half r-1≤r-half r := by unfold half; omega
  have le : half r≤r := by unfold half; omega
  simp [SlidePort.Entry.slots,SlidePort.Entry.maxRank,Mapped.shortArgs,SlideHistory.tourCount,SlideHistory.sweepCount,
    max_eq_right h,max_eq_left le,Nat.mul_comm]

/-- Each descending prefix has its own durable descriptor group. Moving the
frontier to childWork keeps the emitted query payloads live across siblings. -/
def openChunk : Text := seqs [move chunk SlideCalls.cursor,offset SlideCalls.cursor SlideCalls.cursor 3,get chunk 151,get SlideCalls.zeroSlot 152,poke 0 152,
  get lastChunk 151,.ifPos 151 (fieldTo 0 chunk) (move firstChunk chunk),move lastChunk chunk]
def closeChunk : Text := seqs [get chunk 151,fieldTo 1 directory,fieldTo 2 chunkCount,addSlot totalCount totalCount chunkCount]

def flattenItem : Text := seqs [get nextChunk 151,peek 0 230,peek 1 231,peek 2 232,
  put nextChunk 230,put childDesc 231,put chunkCount 232,mulSlot sizeTmp fiveSlot chunkCount,
  SlideCopy.fromSlots sizeTmp childDesc dstCursor,addSlot dstCursor dstCursor sizeTmp,get nextChunk 234]

def flatten : Text := seqs [move directory SlideCalls.cursor,move dstCursor SlideCalls.cursor,move nextChunk firstChunk,
  get nextChunk 234,.whilePos 234 flattenItem,move SlideCalls.cursor dstCursor]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionProgram
