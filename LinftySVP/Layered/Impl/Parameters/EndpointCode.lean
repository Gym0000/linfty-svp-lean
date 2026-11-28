import LinftySVP.Layered.Impl.Preprocess.RadiusMatrix
import LinftySVP.Layered.Impl.ReduceBasis.Normalize

/-! Each inverse row is traversed as a sequence of singleton columns: the
radius kernel then sums its absolute entries. For the upper endpoint, each
original column supplies its maximum absolute entry. Taking the maximum of
their reciprocals permits the same outer comparison on both traversals. -/

namespace LinftySVP.Layered.Main.Impl.Parameters.Endpoints
open Algorithm Structured Model Kit Preprocess.Radius ReduceBasis

/-- Restore the root registers from the saved top and the original dimension.
221 is the dimension and 220 is the first canonical inverse numerator. -/
def restore : Ops :=
  [.const 0 258,.const 1 257,.const 9 1,.const 10 0,.const 12 2,
   .add 215 0 9,.load 221 215,.mul 219 221 221,.mul 218 219 12,.add 215 0 12,
   .add 218 215 218,.load 2 218,.const 220 3,.mul 220 219 220,.add 220 218 220,
   .const 218 6,.add 220 220 218]

def beginScan (inverse : Bool) : Ops :=
  [.const 9 1,.const 10 0,.const 12 2,.add 223 221 10,.const 226 0,.const 227 1] ++
    if inverse then [.add 222 220 10,.add 224 221 221] else [.add 222 0 12,.const 224 2]

def rowStart : Ops :=
  [.add 36 222 10,.add 37 221 10,.const 5 1,.const 43 2,.const 38 0,.const 39 1]
def columnStart : Ops :=
  [.add 41 222 10,.add 42 221 10,.add 43 221 221,.const 44 0,.const 45 1]

def sample (inverse : Bool) : Text :=
  if inverse then .seq (block rowStart) (.seq scanMatrix (block [.add 46 38 10,.add 47 39 10]))
  else .seq (block columnStart) (.seq scanColumn (block [.add 46 45 10,.add 47 44 10]))

def bestPair : Ops := [.add 44 226 10,.add 45 227 10]
def tick : Ops := [.add 226 44 10,.add 227 45 10,.add 222 222 224,.sub 223 223 9]

def body (inverse : Bool) : Text :=
  .seq (sample inverse) (.seq (block bestPair) (.seq selectMax (block tick)))

def save (inverse : Bool) : Ops :=
  let dst : Fin 256 := if inverse then 200 else 202
  let next : Fin 256 := if inverse then 201 else 203
  [.const 209 0,.add dst 10 209,.add next 11 209]

def scan (inverse : Bool) : Text :=
  .seq (block (beginScan inverse)) (.seq (.whilePos 223 (body inverse))
    (.seq (block [.add 20 227 10,.add 21 226 10]) (.seq Normalize.code (block (save inverse)))))

def code : Text := .seq (block restore) (.seq (scan true) (scan false))

end LinftySVP.Layered.Main.Impl.Parameters.Endpoints
