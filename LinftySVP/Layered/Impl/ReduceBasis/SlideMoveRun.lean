import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveBranch

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def region {m d n hist} (l : Layout m d n hist) (limit : ℕ) :=
  Finset.Ico 3 257 ∪ Finset.Ico l.rp (l.rp+5) ∪ Finset.Ico l.zp (l.zp+n+2*(m*n)) ∪
    Finset.Ico l.dst (l.dst+2*(d*d)) ∪ Finset.Ico l.fp (l.fp+80) ∪ Finset.Ico (l.fp+87) limit
def returned {m d n hist} (l : Layout m d n hist) (r : Run (Change d)) (u : Memory) :=
  SlideMemory.Known (exitWords l r) u ∧ SlideDurable.Packed u (hist++r.calls) l.desc l.data

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
