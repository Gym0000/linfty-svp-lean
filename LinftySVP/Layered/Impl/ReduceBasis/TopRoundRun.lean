import LinftySVP.Layered.Impl.ReduceBasis.TopColumn

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Rule reg field basis)

def columnOutputs {n r} (c : ColumnLayout n r) (j : Fin n) (B : RationalBasis n) :=
  [reg 3 c.fp,field c.fp 6 (j.val+1),reg 9 (n-(j.val+1)),basis c.packet (oneRound B j).out]

macro "top_round_bounds" : tactic => `(tactic|
  (simp only [columnArea,selectArea,installArea,suffixArea,SlideMemory.blockArea,SlideMemory.applyArea,
    ColumnLayout.multiply,SlideMemory.fieldWrites,SlideDescriptors.bank,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_union,Finset.mem_Ico] at * <;> omega))
macro "top_round_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; top_round_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; top_round_bounds)
    | (apply SlideMemory.parkCoeff; intro _ _ _; top_round_bounds)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
