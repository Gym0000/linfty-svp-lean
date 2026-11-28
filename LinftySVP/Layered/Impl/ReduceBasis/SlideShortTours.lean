import LinftySVP.Layered.Impl.ReduceBasis.SlideInnerCall

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInner
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)

def ceiling {m d k qs} (l : Layout m d k qs) (extra : ℕ) :=
  max (loopWork l) (max (Gram.limit (l.work+96) m d) extra)

def admin {m d} (B : Mat m d) (k : ℕ) :=
  26+SlideNested.debitTime B+SlideGram.identityFee d+SlideLoopFrame.reserve d (bitsOfVolume B k+1)+154

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInner
