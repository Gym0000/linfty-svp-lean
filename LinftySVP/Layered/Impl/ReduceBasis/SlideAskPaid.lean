import LinftySVP.Layered.Impl.ReduceBasis.SlideAskPrepareFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideAskHistory

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def overhead {m d} (B : Mat m d) (z : Coeff d) := prepareFee m d+SlideQuery.overhead B z+87

theorem commit_price (ms ds os : ℕ) : SlideStraightCost.price (seqs (returnTexts ms ds os))=some 87 := rfl





end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
