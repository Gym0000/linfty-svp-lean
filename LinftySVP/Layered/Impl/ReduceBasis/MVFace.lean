import LinftySVP.Layered.Impl.ReduceBasis.MVLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
open Algorithm Structured Kit C5 ArrayKernel MVTrace

def ratio : R := 132
def winner : R := 134
def visit : Text := seqs [
  block [.mul 138 136 rank,.add 138 facets 138],ratioCode target 138,coeffWidth 138 139,
  block [.add widthArg wb wt,.add widthArg widthArg 139],charge,
  qlt ratio metric (block (qmov ratio metric ++ [mov winner 138])) .skip]

/-- The winner is either a reference into the unmodified input facet list or
the null pointer for the initial zero vector. Strict improvement preserves ties. -/
def body : Text := seqs [block (qset ratio 0 ++ [.const winner 0]),times 136 137 count visit]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
