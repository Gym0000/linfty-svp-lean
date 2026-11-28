import LinftySVP.Layered.Impl.ReduceBasis.SlideTourSweep

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)

def dualArgs := SlideMove.parentBindings 0 1 2 19 41 18 41 20
def beforeCompare {m d k total} (l : Layout m d k total) (B : Mat m d) (past : List Query) (p q : Run (Change d)) :=
  let a := tables l
  let qs := (past++p.calls)++q.calls
  SlideTour.header a (d-k)++[basis l.bp B,change a.p p.out,change a.q q.out,field a.fp 12 (p.localOps+q.localOps),
    field a.fp 13 (max p.peak q.peak),field a.fp 14 (l.desc+5*qs.length),field a.fp 15 (l.data+SlidePort.wordsUsed qs),
    field a.fp 16 qs.length]

macro "tour_dual_bounds" l:ident : tactic => `(tactic|
  (try simp only [prepArea,resumeArea,SlideArena.moveLayout,SlideMove.region,SlideMove.Layout.rp,SlideMove.Layout.zp,
    Bool.true_eq,ite_true,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   tour_arena_bounds $l))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
