import LinftySVP.Layered.Impl.ReduceBasis.SlideMatrices
import LinftySVP.Layered.Impl.ReduceBasis.SlideQuery
import LinftySVP.Layered.Impl.ReduceBasis.SlideHistory

/-! Reentrant parent frames and immutable query payloads. The descriptor
and data cursors address a caller-reserved history below the working arena.
Only the new descriptors and payloads are initialized. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideCalls
open Algorithm Structured Kit ArrayKernel C5 MV
open SlideWorkspace (get put set move addSlot mulSlot twoWords offset)

def rows : ℕ := 0
def rank : ℕ := 1
def B : ℕ := 2
def U : ℕ := 3
def z : ℕ := 4
def k : ℕ := 5
def origin : ℕ := 6
def len : ℕ := 7
def dualFlag : ℕ := 8
def fuel : ℕ := 9
def output : ℕ := 10
def cursor : ℕ := 11
def localOps : ℕ := 12
def peak : ℕ := 13
def descriptor : ℕ := 14
def data : ℕ := 15
def count : ℕ := 16
def changed : ℕ := 17
def zeroSlot : ℕ := 40
def oneSlot : ℕ := 41
def frameWords : ℕ := 96

def beginCode := seqs [set localOps 0,set peak 0,set changed 0,set zeroSlot 0,set oneSlot 1]

/-- Nested frame calls may park registers 4–9. Initialize all six before a
standalone entry can reach its first park, independently of caller scratch. -/
def enterNested : Text := .seq (block [.const 4 0,.const 5 0,.const 6 0,.const 7 0,.const 8 0,.const 9 0]) beginCode

def alloc (out size : ℕ) : Text := .seq (move out cursor) (addSlot cursor cursor size)
def matrix (out m d : ℕ) : Text := .seq (twoWords 50 m d) (alloc out 50)
def compactSquare (out d : ℕ) : Text := .seq (mulSlot 50 d d) (alloc out 50)
def pairVector (out n : ℕ) : Text := .seq (addSlot 50 n n) (alloc out 50)

def toChild (i : ℕ) (r : R) : Text := block [.const 155 (i : ℤ),.add 155 151 155,.store 155 r]
def passField (dstField fromField : ℕ) : Text := .seq (get fromField 152) (toChild dstField 152)

def saved : List (ℕ × R) := [(81,4),(82,5),(83,6),(84,7),(85,8),(86,9)]
def saveInChild := seqs (saved.map fun x => toChild x.1 x.2)
def restore := seqs (saved.map fun x => get x.1 x.2)

/-- Child frame and numerical scratch start above all of the parent's live
arrays. The result buffer and the two history cursors belong to the parent. -/
def invoke (t : Text) (fields : List (ℕ × ℕ)) (returnFlag : Bool := false) : Text := seqs [
  get cursor 151,toChild 80 3,saveInChild,
  seqs ((fields++[(descriptor,descriptor),(data,data),(count,count)]).map fun x => passField x.1 x.2),
  block [.const 152 (frameWords : ℤ),.add 152 151 152],toChild cursor 152,
  block [.const 152 0,.add 3 151 152],t,
  get localOps 216,get peak 217,get descriptor 230,get data 231,get count 232,get changed 233,
  restore,get 80 3,put descriptor 230,put data 231,put count 232,SlideWorkspace.collect localOps peak,
  if returnFlag then block [.const 152 0,.add 9 233 152] else .skip]

def basisSize (m d p : ℕ) : Text := .seq (SlideWorkspace.basisWidth m d p 49) (addSlot 50 50 49)
def coeffSize (d p : ℕ) : Text := .seq (SlideWorkspace.coeffWidth d p 49) (addSlot 50 50 49)
def fee (terms : List Text) : Text := .seq (set 50 0)
  (.seq (seqs terms) (SlideWorkspace.charge 50 localOps peak))

/-- Copy both the basis and the answer into durable storage. Slot 51 keeps
the immutable basis address and 52 the address of its compact answer. The
oracle executes on a second copy above all parked caller state. -/
def ask {o : Oracle} (s : SlideOracle.Interface o) (m d src ans : ℕ) : Text := seqs [
  move 52 data,addSlot 51 data d,SlideMatrices.copyMat m d src 51,SlideMatrices.copyMat m d src cursor,
  seqs (saved.map fun x => put (x.1+7) x.2),
  get descriptor 140,get 52 4,get cursor 5,get m 6,get d 7,block [.const 150 0,.add 8 3 150,.add 3 140 150,
    .add 160 6 150,.add 161 7 150,.add 162 7 7,.add 164 5 150,.const 165 0,.const 166 0,.const 167 0,
    .mul 168 6 162,.add 168 5 168],SlideQuery.code s,
  block [.const 150 0,.add 3 8 150],seqs (saved.map fun x => get (x.1+7) x.2),SlideWorkspace.collect localOps peak,
  get descriptor 140,get 51 141,block [.const 142 2,.add 140 140 142,.store 140 141],
  twoWords 53 m d,addSlot data 51 53,offset descriptor descriptor 5,offset count count 1,move ans 52]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideCalls
