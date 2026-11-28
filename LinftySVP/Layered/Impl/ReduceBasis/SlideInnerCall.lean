import LinftySVP.Layered.Impl.ReduceBasis.SlideInnerLoop
import LinftySVP.Layered.Impl.ReduceBasis.SlideInvokePrepare

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInner
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout low)

def loopWires {m d k qs} (l : Layout m d k qs) (fuel : ℕ) : List Wire :=
  [⟨0,0,m⟩,⟨1,1,d⟩,⟨2,2,l.bp⟩,⟨3,10,l.up⟩,⟨5,5,k⟩,⟨9,18,fuel⟩,⟨10,10,l.up⟩,⟨14,14,l.desc⟩,
   ⟨15,15,l.data⟩,⟨16,16,0⟩]

def loopReport {m d k qs} (l : Layout m d k qs) (r : Run (Change d)) : Report :=
  ⟨r.localOps,r.peak,l.desc+5*r.calls.length,l.data+SlidePort.wordsUsed r.calls,r.calls.length,0⟩

theorem slideModel {m d} (o : Oracle) (B : Mat m d) (k : ℕ) :
    let n := width B+bitsOfVolume B k
    let r := C5.slideLoop o B k (bitsOfVolume B k+1) 1
    C5.slide o B k=⟨r.out,arithmeticFee n+r.localOps,r.calls,max n r.peak⟩ := by
  simp only [C5.slide,C5.arithmetic,Bind.bind,List.nil_append,bitsOfVolume]

macro "inner_call_bounds" l:ident : tactic => `(tactic|
  (try simp only [SlideShort.childArea,loopArea,loopFp,loopWork,SlideInvoke.prepArea,SlideInvoke.resumeArea,
    SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   short_layout $l))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInner
