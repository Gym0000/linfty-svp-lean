import LinftySVP.Layered.Impl.ReduceBasis.SlideShortFinish
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortOpening

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def parentArea (fp top : ℕ) := Finset.Ico 3 257 ∪ Finset.Ico fp top

def suffixCost {m d k} (o : Oracle) (B : Mat m d) (l : Layout m d k (C5.slide o B k).calls) :=
  let H := projected o B k
  SlideAsk.overhead H (o H).out+meterCost l o B+(15+SlideHead.stepFee d)


end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
