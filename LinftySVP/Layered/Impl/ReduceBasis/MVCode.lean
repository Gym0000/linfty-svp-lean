import LinftySVP.Layered.Impl.ReduceBasis.Rational
import LinftySVP.Layered.Impl.ReduceBasis.Parity

/-! Fixed RAM fragments used by the MV13 routines. Matrix strides are in
words. Integer vectors are compact. A null vector or point pointer denotes
the zero vector. Rational memory and register pairs are canonical. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit

abbrev R := Fin 256
abbrev I := Named.Op R
def seqs (xs : List Text) : Text := xs.foldr .seq .skip
def op (o : I) : Text := .atom o
def zero : R := 44
def one : R := 45
def two : R := 46
def flag : R := 47
def addr : R := 48
def aux : R := 49
def constants := block [.const zero 0,.const one 1,.const two 2]
def mov (dst src : R) : I := .add dst src zero
def inc (r : R) : I := .add r r one
def dec (r : R) : I := .sub r r one
def times (i left n : R) (body : Text) : Text :=
  .seq (block [.const i 0,mov left n])
    (.whilePos left (.seq body (block [inc i,dec left])))
def ifLT (a b : R) (yes no : Text) : Text := .seq (op (.sub flag b a)) (.ifPos flag yes no)
def ifLE (a b : R) (yes no : Text) := ifLT b a no yes
def getZ (dst base i : R) : Text :=
  .ifPos base (block [.add addr base i,.load dst addr]) (op (.const dst 0))
def setZ (base i src : R) : Text := block [.add addr base i,.store addr src]
def qset (q : R) (n : ℤ) : Ops := [.const q n,.const (q+1) 1]
def qmov (dst src : R) : Ops := [mov dst src,mov (dst+1) (src+1)]
def qread (dst atPtr : R) : Ops := [.load dst atPtr,.add addr atPtr one,.load (dst+1) addr]
def qwrite (atPtr src : R) : Ops := [.store atPtr src,.add addr atPtr one,.store addr (src+1)]
def getQ (dst base i : R) : Text :=
  .ifPos base (block ([.add aux i i,.add aux base aux] ++ qread dst aux)) (block (qset dst 0))
def setQ (base i src : R) : Text := block ([.add aux i i,.add aux base aux] ++ qwrite aux src)
def qbin (k : Rational.Kind) (dst a b : R) : Text :=
  seqs [block (qmov 10 a ++ qmov 12 b),Rational.code k,block (qmov dst 10)]
def qlt (a b : R) (yes no : Text) : Text :=
  .seq (block [.mul addr a (b+1),.mul aux b (a+1),.sub flag aux addr]) (.ifPos flag yes no)
def qle (a b : R) (yes no : Text) : Text := qlt b a no yes

def rows : R := 160
def rank : R := 161
def stride : R := 162
def basis : R := 164
def target : R := 165
def facets : R := 166
def count : R := 167
def arena : R := 168
def current : R := 169
def residual : R := 170
def trial : R := 171
def table : R := 186
def slots : R := 187
def ledger : R := 216
def peak : R := 217
def wb : R := 152
def wt : R := 153
def widthArg : R := 154

/-- The two ledger registers accumulate exactly the local fee and the maximum
arithmetic argument. The enclosing entry initializes them once. -/
def charge : Text := seqs [
  block [.add 126 widthArg two,.mul 126 126 126,.mul 126 126 126,.mul 126 126 126,
    .const 127 64,.mul 126 126 127,.add ledger ledger 126],
  ifLT peak widthArg (op (mov peak widthArg)) .skip]

/-- Signed magnitude bit length. Only 50, 51 and the indicated output change. -/
def bitLength (src dst : R) : Text := seqs [
  .ifPos src (op (mov 50 src)) (op (.sub 50 zero src)),
  op (.const 51 0),.whilePos 50 (block [.ediv 50 50 two,inc 51]),op (mov dst 51)]

def basisCell (dst i j : R) : Text :=
  block ([.mul addr i stride,.add aux j j,.add addr basis addr,.add aux addr aux] ++ qread dst aux)

/-- Width of one point, one integer vector, or the active rectangular basis.
The physical row stride stays fixed when the active rank shrinks. -/
def pointWidth (p dst : R) : Text := seqs [
  op (.const dst 1), times 61 62 rows (seqs [getQ 63 p 61,bitLength 63 65,bitLength 64 66,
    block [.add dst dst 65,.add dst dst 66,inc dst]])]
def coeffWidth (p dst : R) : Text := seqs [
  op (.const dst 1), times 61 62 rank (seqs [getZ 63 p 61,bitLength 63 65,block [.add dst dst 65,inc dst]])]
def basisWidth : Text := seqs [
  bitLength rows 65,bitLength rank 66,
  block [.add wb 65 66,.add wb wb wb,.add wb wb rows,.add wb wb rank,.const 67 3,.add wb wb 67],
  times 58 59 rows (times 61 62 rank (seqs [basisCell 63 58 61,bitLength 63 65,bitLength 64 66,
    block [.add 65 65 66,.add 65 65 65,.add wb wb 65,.add wb wb 67]]))]
def dimensions : Text := .seq basisWidth (pointWidth target wt)

def copyZ (dst src : R) : Text :=
  times 116 117 rank (.seq (getZ 118 src 116) (setZ dst 116 118))
def fillZero (dst : R) : Text := times 116 117 rank (setZ dst 116 zero)
def addZ (dst a b : R) : Text := times 116 117 rank (seqs [
  getZ 118 a 116,getZ 119 b 116,op (.add 118 118 119),setZ dst 116 118])
def subScaled (dst v scale : R) : Text := times 116 117 rank (seqs [
  getZ 118 dst 116,getZ 119 v 116,block [.mul 119 119 scale,.sub 118 118 119],setZ dst 116 118])

/-- `rowValue` is the canonical value of the current row times a compact integer vector. -/
def rowValue : R := 90
def positionRow (row z : R) : Text := seqs [block (qset rowValue 0),
  times 92 93 rank (seqs [basisCell 94 row 92,getZ 96 z 92,op (.const 97 1),
    qbin .mul 98 94 96,qbin .add rowValue rowValue 98])]
def residualTo (dst t z : R) : Text := times 100 101 rows (seqs [
  positionRow 100 z,getQ 102 t 100,qbin .add 104 102 rowValue,setQ dst 100 104])

/-- Score and face ratio share only the row product. The target and coefficients
may point into distinct parent buffers, including a prefix of the original basis. -/
def metric : R := 108
def scoreCode (t z : R) : Text := seqs [block (qset metric 0),
  times 100 101 rows (seqs [positionRow 100 z,getQ 102 t 100,qbin .add 104 102 rowValue,
    qbin .mul 106 104 104,qbin .add metric metric 106])]
def ratioCode (t z : R) : Text := seqs [block (qset metric 0 ++ qset 110 0),
  times 100 101 rows (seqs [positionRow 100 z,getQ 102 t 100,qbin .mul 104 102 rowValue,
    qbin .add metric metric 104,qbin .mul 106 rowValue rowValue,qbin .add 110 110 106]),
  qbin .add metric metric metric,qbin .div metric metric 110]

def powerTwo (exponent dst : R) : Text := seqs [block [.const dst 1,mov 52 exponent],
  .whilePos 52 (block [.add dst dst dst,dec 52])]
def keyOf (z dst : R) : Text := seqs [block [mov 80 z,mov 81 rank],Parity.code,op (mov dst 82)]

def initLedger : Text := block [.const ledger 0,.const peak 0]
def start (body : Text) : Text := seqs [constants,initLedger,body]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
