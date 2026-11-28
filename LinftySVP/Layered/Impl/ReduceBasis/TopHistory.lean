import LinftySVP.Layered.Impl.ReduceBasis.TopChildLayout
import LinftySVP.Layered.Impl.ReduceBasis.TopVolume

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Rule reg field basis)

def historyArea (fp cp m d : ℕ) := volumeArea fp cp m d ∪ Finset.Ico (fp+33) (fp+38)
def historyInputs {m d} (B : Mat m d) (fp cp src : ℕ) := [reg 3 fp,field fp 0 m,field fp 18 d,
  field fp 19 src,field fp 11 cp,field fp 41 1,basis src B]

macro "top_history_bounds" : tactic => `(tactic|
  (simp only [historyArea,volumeArea,SlideMemory.fieldWrites,SlideDescriptors.bank,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))
macro "top_history_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; top_history_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; top_history_bounds)))

def installArgs {m d} (B : Mat m d) (z : Coeff d) : SlidePort.Args m d := {basis := B,coeff := z}

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
