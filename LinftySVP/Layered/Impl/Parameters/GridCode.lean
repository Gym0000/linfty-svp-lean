import LinftySVP.Layered.Impl.ReduceBasis.Normalize

/-! Registers 200/201 hold the canonical current scale, 202/203 the upper
endpoint, 204/205 the increment ratio and 206 the next output address. The
comparison accepts equality. Each successful iteration writes a canonical
pair and normalizes the successor before the next comparison. -/

namespace LinftySVP.Layered.Main.Impl.Parameters.Grid
open Algorithm Structured Model Kit ReduceBasis

def compare : Ops :=
  [.mul 210 202 201,.mul 211 200 203,.sub 210 210 211,.add 210 210 208]

def emit : Ops :=
  [.store 206 200,.add 206 206 208,.store 206 201,.add 206 206 208,
   .add 207 207 208,.mul 20 200 204,.mul 21 201 205]

def advance : Ops := [.add 200 10 209,.add 201 11 209]
def body : Text := .seq (block emit) (.seq Normalize.code (.seq (block advance) (block compare)))
def code : Text := .seq (block compare) (.whilePos 210 body)

end LinftySVP.Layered.Main.Impl.Parameters.Grid
