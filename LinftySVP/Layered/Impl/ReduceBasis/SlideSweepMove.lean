import LinftySVP.Layered.Impl.ReduceBasis.SlideSweepFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp moveLayout)

macro "sweep_move_bounds" l:ident : tactic => `(tactic|
  (try simp only [SlideMove.region,SlideMove.Layout.rp,SlideMove.Layout.zp,SlideArena.moveLayout,prepArea,resumeArea,
    Bool.false_eq_true,ite_false,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   sweep_frame_bounds $l))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
