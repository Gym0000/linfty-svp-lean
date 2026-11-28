import LinftySVP.Layered.Impl.ReduceBasis.SlideShortRun
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortEnter
import LinftySVP.Layered.Impl.ReduceBasis.SlideInvokeReturn

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke

def childArea {m d k qs} (l : Layout m d k qs) (top : ℕ) :=
  Finset.Ico 3 257 ∪ Finset.Ico l.desc (l.desc+5*qs.length) ∪ Finset.Ico l.data l.zp ∪
    Finset.Ico l.up l.cp ∪ Finset.Ico l.work (l.work+80) ∪ Finset.Ico (l.work+87) top

def report {m d k} (r : Run (Change d)) (l : Layout m d k r.calls) : Report :=
  ⟨r.localOps,r.peak,l.rp,l.zp,r.calls.length,0⟩
def childWords {m d k} (r : Run (Change d)) (l : Layout m d k r.calls) :=
  [reg 3 l.work,change l.up r.out]++(report r l).fields l.work

macro "short_call_bounds" l:ident : tactic => `(tactic|
  (try simp only [childArea,enterArea,resumeArea,parentArea,Layout.cp,Layout.rp,Layout.zp,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   short_layout $l))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
