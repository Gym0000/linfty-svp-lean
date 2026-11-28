import LinftySVP.Layered.Impl.ReduceBasis.SlidePort
import LinftySVP.Layered.Impl.ReduceBasis.SizeContract

/-! The public matrix is updated in place. Register 3 is reloaded from the
packet break after standalone child calls. Its old value on entry is unused.
A round reuses the same high arena after consuming each child result. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit C5
open MV (seqs op)
open SlideWorkspace (get put set move addSlot subNat mulSlot offset twoWords)
open SlideCalls (rows rank B origin zeroSlot oneSlot cursor)

/-- Slots in the root frame. The numerical macros use 40--53 internally. -/
abbrev suffixRank : ℕ := 18
abbrev projection : ℕ := 19
abbrev coeff : ℕ := 20
abbrev embedded : ℕ := 22
abbrev product : ℕ := 23
abbrev queryRecord : ℕ := 24

abbrev childBasis : ℕ := 26
abbrev childChange : ℕ := 27
abbrev childCoeff : ℕ := 28
abbrev childOut : ℕ := 29
abbrev childDesc : ℕ := 30
abbrev childData : ℕ := 31
abbrev childScratch : ℕ := 32
abbrev volumeFuel : ℕ := 33
abbrev blockLen : ℕ := 34
abbrev historyCount : ℕ := 35

/-- Read n from the length-prefixed packet. The owned input plane serves as
the successive B buffer. Fixed-size outer allocations dominate every n-j. -/
def enter : Text := seqs [
  block [.load 3 1,.const 142 1,.add 140 0 142,.load 141 140,.add 140 140 142],
  put rows 141, put rank 141, put B 140,
  block [.const 142 (SlideCalls.frameWords : ℤ),.add 142 3 142], put cursor 142,
  set zeroSlot 0, set oneSlot 1, set origin 0,
  SlideCalls.matrix projection rows rank,
  move queryRecord cursor, offset cursor cursor 5, SlideCalls.alloc coeff rank,
  SlideCalls.matrix embedded rank rank, SlideCalls.matrix product rows rank,
  get rank 9]

def rootAgain : Text := op (.load 3 1)

/-- Place the query's flat five-word record and compact answer below its
writable scratch input. The query entry borrows registers 3 through 7. -/
def directQuery (t : Text) : Text := seqs [
  SlideMatrices.copyMat rows suffixRank projection cursor,
  get queryRecord 141,get coeff 4,get cursor 5,get rows 6,get suffixRank 7,
  block [.const 150 0,.add 3 141 150,.add 160 6 150,.add 161 7 150,.add 162 7 7,
    .add 164 5 150,.const 165 0,.const 166 0,.const 167 0,.mul 168 6 162,.add 168 5 168],
  t,rootAgain]

def blockLengthOps : Ops := [.add 141 140 140,.const 142 2,.add 141 141 142,
  .const 142 3,.ediv 141 141 142]

/-- Compute the reserved number of five-word query descriptors from the
actual volume and sweep shape, before laying out the standalone short frame. -/
def measureHistory : Text := seqs [
  get suffixRank 140,block blockLengthOps,put blockLen 141,
  SlideMatrices.volume rows suffixRank projection blockLen volumeFuel 36,
  subNat 36 suffixRank blockLen,subNat 37 blockLen oneSlot,subNat 37 37 36,
  offset 37 37 3,mulSlot historyCount volumeFuel 37,offset historyCount historyCount 1]

/-- Shared addresses agree with SlidePort.seed. For install there are zero
history slots. Both selected block lengths are bounded by suffixRank. -/
def childLayout : Text := seqs [
  offset childBasis cursor SlideCalls.frameWords,
  twoWords 36 rows suffixRank,addSlot childChange childBasis 36,
  twoWords 37 suffixRank suffixRank,addSlot childCoeff childChange 37,
  addSlot childOut childCoeff suffixRank,addSlot childDesc childOut 37,
  set 38 5,mulSlot 38 historyCount 38,addSlot childData childDesc 38,
  addSlot 38 rows rows,offset 38 38 1,mulSlot 38 38 suffixRank,
  mulSlot 38 historyCount 38,addSlot childScratch childData 38,
  SlideMatrices.copyMat rows suffixRank projection childBasis]

def frameFields : List (ℕ × ℕ) := [
  (0,rows),(1,suffixRank),(2,childBasis),(3,childChange),(4,childCoeff),(5,blockLen),
  (6,zeroSlot),(7,zeroSlot),(8,zeroSlot),(9,zeroSlot),(10,childOut),(11,childScratch),
  (14,childDesc),(15,childData),(16,zeroSlot)]

def childCall (t : Text) : Text := seqs [
  get cursor 151,seqs (frameFields.map fun f => SlideCalls.passField f.1 f.2),
  get cursor 3,t,rootAgain]

def shortCall (t : Text) : Text := seqs [measureHistory,childLayout,childCall t,
  SlideCopy.fromSlots suffixRank childOut coeff]

def selectCode (queryText shortText : Text) : Text := seqs [
  get suffixRank 140,block [.const 141 64,.sub 141 141 140],
  .ifPos 141 (directQuery queryText) (shortCall shortText)]

def installChange : Text := seqs [set historyCount 0,set blockLen 0,childLayout,
  SlideCopy.fromSlots suffixRank coeff childCoeff,childCall SlideProgram.install]

/-- The child specifies the integer numerators. Write adjacent denominators
equal to 1 while embedding, including the prefix identity and off-block zeros. -/
def embedChange : Text := seqs [
  get rows 160,get rank 161,get childOut 164,get origin 167,get suffixRank 168,get embedded 166,
  SlideMatrices.row.code (SlideMatrices.col.code (.seq SlideMatrices.select (SlideMatrices.writeInteger true)))]

def suffixPass (src cut : ℕ) : Text := seqs [
  SlideMatrices.copyMat rows rank src cursor,SlideWorkspace.layout rows rank cursor,
  get cut 174,SizePass.code,put 42 173,SlideMatrices.copyMat rows rank 42 B]

def roundCode (queryText shortText : Text) : Text := seqs [
  subNat suffixRank rank origin,SlideMatrices.blockMatrix rows rank B origin suffixRank projection,
  selectCode queryText shortText,installChange,embedChange,
  SlideMatrices.applyChange rows rank B embedded product,suffixPass product origin,
  offset origin origin 1,subNat suffixRank rank origin,get suffixRank 9]

def kernel (queryText shortText : Text) : Text :=
  seqs [enter,.whilePos 9 (roundCode queryText shortText),suffixPass B zeroSlot]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
