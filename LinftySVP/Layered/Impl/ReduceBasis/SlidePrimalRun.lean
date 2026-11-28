import LinftySVP.Layered.Impl.ReduceBasis.SlidePrimalLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePrimal
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke

macro "primal_bounds" l:ident : tactic => `(tactic|
  (try simp only [area,SlideNested.startArea,SlideAsk.area,SlideAsk.prepArea,SlideAsk.oracleArea,SlideAsk.returnArea,
   Layout.ask,SlidePlacedInstall.area,SlidePlacedInstall.workArea,Layout.child,SlidePlacedInstall.Layout.base,
   SlidePlacedInstall.Layout.work,prepArea,resumeArea,SlideDescriptors.bank,SlideDurable.words,Finset.mem_union,
   Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   primal_layout $l))
macro "primal_safe" l:ident : tactic => `(tactic|
  (repeat' apply And.intro
   all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _) | (apply parkCoeff; intro _ _ _)
   all_goals primal_bounds $l))



end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePrimal
