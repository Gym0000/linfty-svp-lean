import LinftySVP.Layered.Impl.Gamma.Shift

namespace LinftySVP.Layered.Main.Impl.Parameters.Packet
open Algorithm Structured Model Kit

/-- Preserve Q and move the basis backwards by one cell, including its dimension. -/
def prepare : Ops :=
  [.const 208 1,.const 209 0,.const 9 1,.add 214 80 209,.load 83 0,
   .add 80 0 83,.add 80 80 208,.add 81 80 208,.add 216 81 209]

def header : Ops :=
  [.add 206 0 208,.store 206 209,.add 206 216 209,.store 206 94,
   .add 206 206 208,.store 206 214,.add 206 206 208,.store 206 8,
   .add 206 206 208,.store 206 85,.add 212 206 208,.add 206 212 208,
   .const 207 0,.mul 205 221 221,.mul 205 205 221,.add 204 205 208]

def beginOutput : Text := .seq (block prepare) (.seq Gamma.Shift.code (block header))

/-- The cursor points to the first free cell, including on the equality endpoint. -/
def finish : Ops := [.store 212 207,.sub 218 206 0,.sub 218 218 208,.store 0 218,.store 1 206]

end LinftySVP.Layered.Main.Impl.Parameters.Packet
