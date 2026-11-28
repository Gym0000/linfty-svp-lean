import LinftySVP.Layered.Impl.ReduceBasis.TopRounds
import LinftySVP.Layered.Impl.ReduceBasis.SlideAskFields

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Rule reg field)

def rootWrites (fp : ℕ) := Finset.Ico 3 257 ∪ Finset.Ico fp (fp+96)
def openOps : Ops := [.load 3 1,.const 142 1,.add 140 0 142,.load 141 140,.add 140 140 142]
def cursorOps : Ops := [.const 142 (SlideCalls.frameWords : ℤ),.add 142 3 142]


end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
