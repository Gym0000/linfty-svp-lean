import LinftySVP.Layered.Impl.ReduceBasis.SlideMemoryOps
import LinftySVP.Layered.Impl.ReduceBasis.SlideFuelReachable
import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameInputs
import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFrameSeed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLoopFrame
open Algorithm Structured Kit C5 SlideSteps

def wrapper (d : ℕ) := 26+SlideFrameCopy.copyFee (2*(d*d))+9
def reserve (d n : ℕ) := wrapper d+SlideFuel.reserve n

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLoopFrame
