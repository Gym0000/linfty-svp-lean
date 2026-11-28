import LinftySVP.Layered.Impl.ReduceBasis.SlidePort
import LinftySVP.Layered.Impl.ReduceBasis.SlideStraightCost
import LinftySVP.Layered.Impl.ReduceBasis.SlideLoopReserve

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweep
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def frameReserve (d : ℕ) := 26+SlideFrameCopy.copyFee (2*(d*d))+6

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweep
