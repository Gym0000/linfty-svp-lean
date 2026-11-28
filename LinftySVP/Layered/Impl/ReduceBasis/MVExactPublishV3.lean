import LinftySVP.Layered.Impl.ReduceBasis.MVExactHeadersV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def publishFields {d} (s : Run (Change d)) (parent rows origin up dir cursor : ℕ) :=
  [field parent 10 up,field parent 76 dir,field parent 58 s.calls.length,
    field parent 0 rows,field parent 1 d,field parent 2 origin,field parent 11 cursor,
    field parent 12 s.localOps,field parent 13 s.peak]


end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
