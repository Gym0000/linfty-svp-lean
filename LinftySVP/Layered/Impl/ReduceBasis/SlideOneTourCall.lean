import LinftySVP.Layered.Impl.ReduceBasis.SlideFullTour

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOneTour
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)
open SlideInner (loopFp loopWork)

def bindings : List (ℕ × ℕ) := [(0,0),(1,1),(2,2),(3,10),(5,5),(10,10)]
def wires {m d k total} (l : Layout m d k total) (past : List Query) : List Wire :=
  [⟨0,0,m⟩,⟨1,1,d⟩,⟨2,2,l.bp⟩,⟨3,10,l.up⟩,⟨5,5,k⟩,⟨10,10,l.up⟩,
   ⟨14,14,l.desc+5*past.length⟩,⟨15,15,l.data+SlidePort.wordsUsed past⟩,⟨16,16,past.length⟩]
def low (n : ℕ) (tag : Bool) : Low := ⟨0,0,0,0,n,tag.toNat⟩
def staged {m d k total} (l : Layout m d k total) (B : Mat m d) (fuel n : ℕ) (U : Change d) (s : Ledger) (tag : Bool) :=
  [field (loopFp l) 12 s.ops,reg 8 n,reg 9 tag.toNat]++SlideInner.payloadWords l B fuel U s.calls s.peak
def returned {m d k total} (l : Layout m d k total) (B : Mat m d) (fuel n : ℕ) (s : Ledger) (r : Run (Bool × Change d)) :=
  SlideInner.payloadWords l B fuel r.out.2 (s.calls++r.calls) (max s.peak r.peak)++
    [field (loopFp l) 12 (s.ops+r.localOps),reg 8 n,reg 9 r.out.1.toNat]

macro "one_tour_bounds" l:ident : tactic => `(tactic|
  (try simp only [SlideTourFrame.area,SlideInner.loopArea,prepArea,resumeArea,SlideDescriptors.bank,SlideDurable.words,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   tour_arena_bounds $l))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOneTour
