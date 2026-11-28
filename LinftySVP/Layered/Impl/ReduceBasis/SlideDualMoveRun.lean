import LinftySVP.Layered.Impl.ReduceBasis.SlideDualMoveFinish

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlidePrimal (Layout)

def callArea {m d hist} {o : Oracle} (s : SlideOracle.Interface o) (l : Layout m d hist) :=
  prepArea (work l) ∪ SlideSingle.region (child l) (SlideSingle.primalTop s (child l)) ∪ resumeArea l.fp
noncomputable def fee {m d hist} (o : Oracle) (B : Mat m d) (l : Layout m d hist) :=
  188+beforeFee l B+(73+SlidePrimal.fee o (reverseDual B) (child l)+63)+SlideBudget.actual (finish o B l)

macro "dual_call_bounds" l:ident : tactic => `(tactic|
  (try simp only [callArea,SlideSingle.region,child,prepArea,resumeArea,SlideDescriptors.bank,Layout.cp,Layout.rp,
     Layout.zp,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   dual_layout $l))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
