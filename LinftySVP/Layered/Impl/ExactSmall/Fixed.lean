import LinftySVP.Layered.Impl.ExactSmall.LLL
import LinftySVP.Layered.Impl.ReduceBasis.Coefficient
import LinftySVP.Layered.Impl.ReduceBasis.BadPair

/-! The fixed LLL pass used by the exact-small slot. Rational pairs stay
in row-major order throughout. The GS table starts at the packet break,
and the seven-word rows consumed by BadPair follow the GS table. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall.Fixed
open Algorithm Structured Kit

private abbrev Reg := Fin 256
private def sequence (texts : List Text) : Text := texts.foldr .seq .skip
private def copy (d s : Reg) : Named.Op Reg := .add d s 150
private def column (d array index : Reg) : Ops := [.mul 198 index 152,.add d array 198]
private def loadPair (num den ptr : Reg) : Ops := [.load num ptr,.add 199 ptr 151,.load den 199]
private def putPair (num den ptr : Reg) : Ops := [.store ptr num,.add 199 ptr 151,.store 199 den]
private def header (x y : Reg) : Ops := [copy 90 x,copy 91 154,copy 92 y,copy 93 154,copy 94 153]
private def dot (x y : Reg) : Text := .seq (block (header x y)) ReduceBasis.DotProduct.code
private def coeff (x g : Reg) : Text := .seq (block (header x g)) ReduceBasis.Coefficient.code

/-- 170 and 171 walk destination and source columns. 173/174 retain the
scalar through all rational operations on the row. -/
private def walk (dst src : Reg) (body : Text) : Text :=
  .seq (block [copy 170 dst,copy 171 src,copy 172 153]) (.whilePos 172 (.seq body
    (block [.add 170 170 154,.add 171 171 154,.sub 172 172 151])))

private def copyColumn (dst src : Reg) : Text := walk dst src
  (block (loadPair 175 176 171 ++ putPair 175 176 170))

private def subtractColumn (dst src : Reg) : Text := walk dst src (sequence [
  block (loadPair 10 11 171 ++ [copy 12 173,copy 13 174]),ReduceBasis.Rational.code .mul,
  block ([copy 12 10,copy 13 11] ++ loadPair 10 11 170),ReduceBasis.Rational.code .sub,
  block (putPair 10 11 170)])

/-- The numerator of each projection uses the original column of this
GS sweep, as in gsData. Each completed projection is subtracted from the
new column already stored in scratch. -/
private def projection : Text := sequence [
  block (column 167 156 164),coeff 162 167,block [copy 173 10,copy 174 11],
  subtractColumn 163 167,block [.add 164 164 151,.sub 165 165 151]]

private def gsColumn : Text := sequence [
  block (column 162 155 160 ++ column 163 156 160),copyColumn 163 162,
  block [.const 164 0,copy 165 160],.whilePos 165 projection,
  block [.add 160 160 151,.sub 161 161 151]]

def gramSchmidt : Text := .seq (block [.const 160 0,copy 161 153]) (.whilePos 161 gsColumn)

/-- Both loops descend. Columns preceding j still contain their original
entries while column j becomes the residual for its next coefficient. -/
private def reductionStep : Text := sequence [
  block ([.sub 164 164 151] ++ column 166 155 164 ++ column 167 156 164),
  coeff 162 167,block [copy 173 12,copy 174 151],subtractColumn 162 166]

private def reduceColumn : Text := .seq
  (block ([.sub 161 161 151] ++ column 162 155 161 ++ [copy 164 161])) (.whilePos 164 reductionStep)

def sizeReduce : Text := .seq (block [copy 161 153]) (.whilePos 161 reduceColumn)

private def appendPair : Ops := [.store 182 10,.add 182 182 151,.store 182 11,.add 182 182 151]

/-- Each physical row contains j, both squared GS lengths and the signed
cross dot product tested by the published first-failing-pair scan. -/
private def cacheRow : Text := sequence [
  block ([.sub 164 160 151] ++ column 166 156 164 ++ column 167 156 160 ++ column 162 155 160 ++
    [.store 182 160,.add 182 182 151]),
  dot 166 166,block appendPair,dot 167 167,block appendPair,dot 162 166,block appendPair,
  block [.add 160 160 151,.sub 161 161 151]]

def cachePairs : Text := .seq (block [copy 160 151,.sub 161 153 151,copy 182 157]) (.whilePos 161 cacheRow)

private def swapColumns : Text := walk 166 167 (block
  (loadPair 175 176 170 ++ loadPair 177 178 171 ++ putPair 177 178 170 ++ putPair 175 176 171))

def exchange : Text := .ifPos 112 (.seq
  (block ([.sub 164 112 151] ++ column 166 155 164 ++ column 167 155 112 ++ [.const 100 1]))
  swapColumns) (block [.const 100 0])

private def layout : Ops := [.add 155 0 152,.load 156 1,.mul 154 152 153,.mul 157 154 153,.add 157 156 157]

def general : Text := sequence [block layout,gramSchmidt,sizeReduce,gramSchmidt,cachePairs,
  block [copy 110 157,.sub 111 153 151],ReduceBasis.BadPair.code,exchange]

def test : Ops := [.const 150 0,.const 151 1,.const 152 2,.add 155 0 151,.load 153 155,.sub 159 153 151]
def pass : Text := .seq (block test) (.ifPos 159 general (block [.const 100 0]))
def code : Text := WithLLL.code (LLL.code pass)

end LinftySVP.Layered.Main.Impl.ExactSmall.Fixed
