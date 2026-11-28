import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveRun

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke

macro "move_invoke_bounds" l:ident : tactic => `(tactic|
  (try simp only [prepArea,resumeArea,SlideDurable.words,SlideDescriptors.bank,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   move_layout $l))

def parentBindings (ms ds bs us ss ls ts os : ℕ) : List (ℕ × ℕ) :=
  [(0,ms),(1,ds),(2,bs),(3,us),(6,ss),(7,ls),(8,ts),(10,os)]
def wires {m d n hist} (l : Layout m d n hist) (ms ds bs us ss ls ts os i : ℕ) (dual : Bool) : List Wire :=
  [⟨0,ms,m⟩,⟨1,ds,d⟩,⟨2,bs,l.bp⟩,⟨3,us,l.up⟩,⟨6,ss,i⟩,⟨7,ls,n⟩,⟨8,ts,dual.toNat⟩,⟨10,os,l.dst⟩,
   ⟨14,14,l.rp⟩,⟨15,15,l.zp⟩,⟨16,16,hist.length⟩]
def caller {m d n hist} (l : Layout m d n hist) (fp ms ds bs us ss ls ts os i old pk : ℕ) (dual : Bool) (x : Low) :=
  [reg 3 fp,field fp 11 l.fp]++x.regs++[field fp ms m,field fp ds d,field fp bs l.bp,field fp us l.up,field fp ss i,
   field fp ls n,field fp ts dual.toNat,field fp os l.dst,field fp 14 l.rp,field fp 15 l.zp,field fp 16 hist.length]++
    [field fp 12 old,field fp 13 pk]
def report {m d n hist} (l : Layout m d n hist) (r : Run (Change d)) : Report :=
  ⟨r.localOps,r.peak,l.rp+5,l.zp+n+2*(m*n),hist.length+1,0⟩
def afterCall {m d n hist} (l : Layout m d n hist) (fp old pk : ℕ) (x : Low) (r : Run (Change d)) :=
  callerExit fp old pk false x (report l r)++[change l.dst r.out]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
