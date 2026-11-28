import LinftySVP.Layered.Impl.ReduceBasis.TopProgram
import LinftySVP.Layered.Impl.ReduceBasis.SlideBlockCaller
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 MV SlideSteps
open SlideMemory (Rule reg field basis)
open SlideWire (word)
open SlideInstall (Data)

private theorem otherPort {p m d cut : ℕ} {i : Port} {z : ℤ} (ne : i≠14)
    (hit : SizePass.headers p m d cut i=some z) : LLL.headers p m d i=some z := by
  fin_cases i <;> first | exact hit | contradiction

def suffixArea (fp p n dst : ℕ) :=
  SlideDescriptors.bank ∪ {fp+42,fp+48} ∪ Finset.Ico p (SizePass.limit p n n) ∪ Finset.Ico dst (dst+2*(n*n))

macro "top_suffix_bounds" : tactic => `(tactic|
  (simp only [suffixArea,SizePass.owned,SlideMemory.copyWrites,SlideMemory.fieldWrites,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc] at * <;> omega))
macro "top_suffix_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; top_suffix_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; top_suffix_bounds)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
