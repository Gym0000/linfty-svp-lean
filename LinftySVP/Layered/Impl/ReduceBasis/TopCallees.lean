import LinftySVP.Layered.Impl.ReduceBasis.TopChildRules

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Rule reg field basis change)

/-- Workspace writes of a column selection. The basis below the query
record and the root's column controls remain parked across both branches. -/
def selectArea (fp cp rp dst d hi : ℕ) :=
  Finset.Ico 3 257 ∪ Finset.Ico (fp+26) (fp+39) ∪ {fp+48} ∪ Finset.Ico rp (rp+5) ∪
    Finset.Ico dst (dst+d) ∪ Finset.Ico cp hi

def selectInputs {m d} (B : Mat m d) (fp cp src rp dst : ℕ) :=
  [reg 3 fp,reg 1 257,reg 257 fp,field fp 0 m,field fp 18 d,field fp 19 src,field fp 11 cp,
   field fp 20 dst,field fp 24 rp,field fp 40 0,field fp 41 1,basis src B]

def installArea (fp cp hi : ℕ) :=
  Finset.Ico 3 257 ∪ Finset.Ico (fp+26) (fp+39) ∪ {fp+48} ∪ Finset.Ico cp hi

def installInputs {m d} (B : Mat m d) (z : Coeff d) (fp cp src zp : ℕ) :=
  [reg 3 fp,reg 1 257,reg 257 fp,field fp 0 m,field fp 18 d,field fp 19 src,field fp 11 cp,
   field fp 20 zp,field fp 40 0,basis src B,SlideMemory.coeff zp z]

macro "top_callee_bounds" : tactic => `(tactic|
  (simp only [selectArea,installArea,historyArea,volumeArea,layoutArea,Marshal.callArea,Marshal.headerArea,
    SlideInstall.region,SlideFrameCopy.external,SlideMemory.fieldWrites,SlideDescriptors.bank,
    SlideCalls.rows,SlideCalls.rank,SlideCalls.cursor,suffixRank,childOut,childCoeff,coeff,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))
macro "top_callee_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; top_callee_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; top_callee_bounds)
    | (apply SlideMemory.parkCoeff; intro _ _ _; top_callee_bounds)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
