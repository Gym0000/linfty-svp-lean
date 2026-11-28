import LinftySVP.Layered.Impl.ReduceBasis.TopNatural
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeEntry

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Rule reg field basis)

def volumeArea (fp cp m d : ℕ) :=
  SlideDescriptors.bank ∪ {fp+48,fp+33,fp+36} ∪ Finset.Ico cp (Gram.limit cp m d)

macro "top_volume_bounds" : tactic => `(tactic|
  (simp only [volumeArea,Gram.owned,SlideMemory.copyWrites,SlideMemory.fieldWrites,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc] at * <;> omega))
macro "top_volume_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; top_volume_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; top_volume_bounds)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
