import LinftySVP.Layered.Impl.ReduceBasis.MVWalk

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.CVP
open Algorithm Structured Kit C5 ArrayKernel MVTrace

def levels : R := 178
def body : Text := seqs [Face.body,fillZero current,
  block [.sub 179 zero Face.ratio,.ediv 179 179 (Face.ratio+1),.sub 179 zero 179],
  bitLength 179 levels,powerTwo levels Walk.scale,op (inc levels),powerTwo rank Walk.fuel,
  .whilePos levels (seqs [Walk.body,block [.ediv Walk.scale Walk.scale two,dec levels]])]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.CVP
