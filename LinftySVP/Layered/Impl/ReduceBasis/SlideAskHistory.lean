import LinftySVP.Layered.Impl.ReduceBasis.SlideAskRun

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

structure Prior {m d} (a : Layout m d) (qs : List Query) (rp zp : ℕ) : Prop where
  descCursor : rp+5*qs.length=a.rp
  dataCursor : zp+SlidePort.wordsUsed qs=a.dst
  belowData : a.rp+5 ≤ zp
  descriptors : Buffer a.fp a.work rp (5*qs.length)
  payload : Buffer a.fp a.work zp (SlidePort.wordsUsed qs)


end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
