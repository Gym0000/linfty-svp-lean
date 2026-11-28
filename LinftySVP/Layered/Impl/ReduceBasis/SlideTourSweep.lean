import LinftySVP.Layered.Impl.ReduceBasis.SlideTourEntry

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)

def sweepArgs : List (ℕ × ℕ) := [(0,0),(1,1),(2,2),(3,3),(5,5),(10,19)]
def sweepWires {m d k total} (l : Layout m d k total) (past : List Query) : List Wire :=
  [⟨0,0,m⟩,⟨1,1,d⟩,⟨2,2,l.bp⟩,⟨3,3,l.up⟩,⟨5,5,k⟩,⟨10,19,(tables l).p⟩,
   ⟨14,14,l.desc+5*past.length⟩,⟨15,15,l.data+SlidePort.wordsUsed past⟩,⟨16,16,past.length⟩]

def sweepArea {m d k total} (l : Layout m d k total) (top : ℕ) :=
  prepArea (sweepFp l) ∪ SlideSweepFrame.area l top ∪ resumeArea (tables l).fp
def afterSweep {m d k total} (l : Layout m d k total) (B : Mat m d) (past : List Query) (r : Run (Change d)) :=
  let f := (tables l).fp
  let h := past++r.calls
  [reg 3 f,field f 12 r.localOps,field f 13 r.peak,field f 14 (l.desc+5*h.length),field f 15 (l.data+SlidePort.wordsUsed h),
   field f 16 h.length,change (tables l).p r.out]++fixed l B++SlideShort.low.regs

macro "tour_sweep_bounds" l:ident : tactic => `(tactic|
  (try simp only [sweepArea,prepArea,resumeArea,SlideSweepFrame.area,SlideDescriptors.bank,SlideDurable.words,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   tour_arena_bounds $l))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
