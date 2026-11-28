import LinftySVP.Layered.Impl.ReduceBasis.TopProgram
import LinftySVP.Layered.Impl.ReduceBasis.TopModel

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5
open ArrayAudit (facts)

def shortArgs {m d} (B : Mat m d) : SlidePort.Args m d := {basis := B, k := blockLength d}

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
