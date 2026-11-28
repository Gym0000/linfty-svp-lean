import LinftySVP.Layered.Impl.ReduceBasis.SlideCopy
import LinftySVP.Layered.Impl.ReduceBasis.SlideDual
import LinftySVP.Layered.Impl.ReduceBasis.SlideTidy
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeEntry

/-! Frame-local dense numerical operations. Frame slot 11 is the first free
word. Each operation uses its caller's output buffer below that address and
can reuse the entire suffix on the following call. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMatrices
open Algorithm Structured Kit ArrayKernel MV
open SlideWorkspace (get put set move addSlot mulSlot twoWords basic)

def row : Counter := ⟨0,20,21,by decide,by decide,by decide⟩
def col : Counter := ⟨1,18,19,by decide,by decide,by decide⟩

/-- Source is row-major. Destination is column-major. Compact entries from
completion are expanded to (z,1); a pair source keeps both of its words. -/
def transferCell (compact : Bool) : Text := block <|
  [.mul 140 180 161,.add 140 140 178] ++
  (if compact then [] else [.add 140 140 140]) ++
  [.add 140 164 140,.load 142 140,.const 141 1] ++
  (if compact then [.const 143 1] else [.add 140 140 141,.load 143 140]) ++
  [.mul 140 178 160,.add 140 140 180,.add 140 140 140,.add 140 166 140,
    .store 140 142,.add 140 140 141,.store 140 143]
def transferCode (compact : Bool) := row.code (col.code (transferCell compact))
def transfer (compact : Bool) (m d src dst : ℕ) : Text :=
  seqs [basic m d src,get dst 166,transferCode compact]

/-- Transposed input V in 164, parent rank in 161, its block origin in
167 and its own rank in 168. Store row-major R=embed(start,V) in 166. -/
def outside : Text := seqs [op (.sub 144 180 178),.ifPos 144 (op (.const 142 0))
  (.seq (op (.sub 144 178 180)) (.ifPos 144 (op (.const 142 0)) (op (.const 142 1))))]
def inside : Text := block [.mul 140 147 168,.add 140 140 146,.add 140 140 140,.add 140 164 140,.load 142 140]
def select : Text := seqs [block [.sub 146 180 167,.sub 147 178 167,.sub 144 167 180],
  .ifPos 144 outside (.seq (op (.sub 144 167 178)) (.ifPos 144 outside
    (.seq (op (.sub 144 168 146)) (.ifPos 144
      (.seq (op (.sub 144 168 147)) (.ifPos 144 inside outside)) outside))))]
def writeInteger (transposed : Bool) : Text := block <|
  (if transposed then [.mul 140 178 161,.add 140 140 180] else [.mul 140 180 161,.add 140 140 178]) ++
  [.add 140 140 140,.add 140 166 140,.store 140 142,.const 141 1,.add 140 140 141,.store 140 141]
def embedCode := row.code (col.code (.seq select (writeInteger false)))
def identity (d dst : ℕ) : Text := seqs [get d 160,get d 161,get dst 166,row.code (col.code (.seq outside (writeInteger true)))]

def cursor : ℕ := 11
def opsField : ℕ := 12
def peakField : ℕ := 13

/-- The numerical macros use frame fields 42–48 internally. -/
def copyMat (m d src dst : ℕ) : Text :=
  .seq (twoWords 48 m d) (SlideCopy.fromSlots 48 src dst)

def applyChange (m d B U out : ℕ) : Text := seqs [
  SlideWorkspace.layout m d cursor,put 42 194,put 43 173,
  copyMat m d B cursor,copyMat d d U 42,
  SlideWorkspace.layout m d cursor,SlideApply.code,copyMat m d 43 out]

def tidy (m d B U out : ℕ) : Text := seqs [
  SlideWorkspace.layout m d cursor,put 42 194,copyMat m d B cursor,copyMat d d U 42,
  basic m d cursor,SlideTidy.code,SlideWorkspace.collect opsField peakField,copyMat d d 42 out]

def lll (m d B out : ℕ) : Text := seqs [copyMat m d B cursor,basic m d cursor,LLL.arrayCode,
  put 42 194,SlideWorkspace.collect opsField peakField,copyMat d d 42 out]

def dual (reverse : Bool) (m d B out : ℕ) : Text := seqs [copyMat m d B cursor,basic m d cursor,
  SlideDual.code reverse false,put 42 173,copyMat m d 42 out]
def returnDual (d U out : ℕ) : Text := seqs [transfer false d d U cursor,basic d d cursor,
  SlideDual.code true true,put 42 173,transfer false d d 42 out]

def blockMatrix (m d B start len out : ℕ) : Text := seqs [copyMat m d B cursor,basic m d cursor,
  get start 182,get len 183,SlideBlock.arrayCode,put 42 184,copyMat m len 42 out]

def combine (d U V out : ℕ) : Text := seqs [SlideWorkspace.layout d d cursor,put 42 194,put 43 172,put 44 195,
  copyMat d d U 42,transfer false d d V 43,SlideWorkspace.layout d d cursor,LLL.multiply,copyMat d d 44 out]

def embedCombine (d U start len V out : ℕ) : Text := seqs [
  SlideWorkspace.layout d d cursor,put 42 194,put 43 172,put 44 195,copyMat d d U 42,
  basic d d V,get start 167,get len 168,get 43 166,embedCode,
  SlideWorkspace.layout d d cursor,LLL.multiply,copyMat d d 44 out]

def squares (m d B out : ℕ) : Text := seqs [copyMat m d B cursor,SlideWorkspace.layout m d cursor,
  Gram.code,put 42 166,addSlot 48 d d,SlideCopy.fromSlots 48 42 out]

def volume (m d B k fuel bits : ℕ) : Text := seqs [copyMat m d B cursor,basic m d cursor,get k 230,
  SlideVolume.arrayCode,put fuel 190,put bits 206]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMatrices
