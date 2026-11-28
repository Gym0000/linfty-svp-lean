import LinftySVP.Layered.Impl.ReduceBasis.TopNatural
import LinftySVP.Layered.Impl.ReduceBasis.TopCalls

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Rule reg field basis fieldWrites)

structure ChildAddrs where
  basis : ℕ
  change : ℕ
  coeff : ℕ
  output : ℕ
  desc : ℕ
  data : ℕ
  scratch : ℕ

def childAddrs (cp m d slots : ℕ) : ChildAddrs :=
  let b := cp+96
  let u := b+2*(m*d)
  let z := u+2*(d*d)
  let out := z+d
  let desc := out+2*(d*d)
  let data := desc+slots*5
  ⟨b,u,z,out,desc,data,data+slots*((m+m+1)*d)⟩

def portAddrs {m d} (cp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) : ChildAddrs :=
  ⟨SlidePort.basisBase cp,SlidePort.changeBase cp m d,SlidePort.coeffBase cp m d,SlidePort.outputBase cp m d,
   SlidePort.descBase cp m d,SlidePort.dataBase cp a e,SlidePort.scratchBase cp a e⟩

theorem canonicalAddrs {m d} (cp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry)
    (rank : e.maxRank a=d) :
    childAddrs cp m d (e.slots a)=portAddrs cp a e := by
  simp only [childAddrs,portAddrs,SlidePort.basisBase,SlidePort.changeBase,SlidePort.coeffBase,
    SlidePort.outputBase,SlidePort.descBase,SlidePort.dataBase,SlidePort.scratchBase,rank,squareRoom,
    SlideCalls.frameWords]
  congr 1 <;> ring

def layoutArea (fp cp m d : ℕ) :=
  SlideDescriptors.bank ∪ Finset.Ico (fp+26) (fp+33) ∪ Finset.Ico (fp+36) (fp+39) ∪ {fp+48} ∪
    Finset.Ico (cp+96) (cp+96+2*(m*d))

def layoutOutputs {m d} (fp : ℕ) (v : ChildAddrs) (B : Mat m d) :=
  [field fp 26 v.basis,field fp 27 v.change,field fp 28 v.coeff,field fp 29 v.output,field fp 30 v.desc,
   field fp 31 v.data,field fp 32 v.scratch,basis v.basis B]

macro "top_layout_bounds" : tactic => `(tactic|
  (simp only [layoutArea,SlideMemory.copyWrites,fieldWrites,SlideDescriptors.bank,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))
macro "top_layout_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; top_layout_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; top_layout_bounds)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
