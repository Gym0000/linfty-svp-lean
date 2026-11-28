import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameMeters
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallRun

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit C5 MV SlideSteps
open ArrayKernel (Represents)
open ArrayAudit (facts)
open SlideMemory (Journal Known Meter reg field)

private theorem meterRoom {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) :
    (∀ x∈meters a fp, x.high) ∧ SlideMemory.Safe (SlideMemory.meterWrites fp) ((meters a fp).flatMap (Meter.args fp)) := by
  let cp := SlidePort.scratchBase fp a .install
  obtain ⟨fb,bz,zo,oc⟩ := seedRoom a fp
  change SlidePort.outputBase fp m d+2*(d*d) ≤ cp at oc
  obtain ⟨cu,ux,xt,tl,le,ew⟩ := offsets cp m d
  constructor
  · intro x hx
    simp only [meters,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> dsimp only [Meter.high] <;> dsimp only [cp] at * <;> omega
  · simp only [meters,Meter.args,SlideMemory.params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      SlideMemory.safe_cons,SlideMemory.safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (SlideMemory.park_scalar ..).mpr
                    | (apply SlideMemory.park_plane; intro _ _ _)
                    | (apply SlideMemory.parkCoeff; intro _ _ _)
    all_goals simp only [SlideMemory.meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,
       Finset.mem_singleton,Finset.mem_Ico] at *
    all_goals dsimp only [cp] at *; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
