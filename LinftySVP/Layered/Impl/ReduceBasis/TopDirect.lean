import LinftySVP.Layered.Impl.ReduceBasis.TopDirectSetup
import LinftySVP.Layered.Impl.ReduceBasis.TopMarshal

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Rule reg field basis)


def directInputs {m d} (B : Mat m d) (fp rp dst p src : ℕ) :=
  [reg 3 fp,reg 1 257,reg 257 fp,field fp 0 m,field fp suffixRank d,field fp projection src,field fp 11 p,
    field fp queryRecord rp,field fp coeff dst,basis src B]


end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
