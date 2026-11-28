import LinftySVP.Layered.Impl.ReduceBasis.SlideDescriptors
import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameLedger
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallSeed
import LinftySVP.Layered.Impl.ReduceBasis.SlideLink

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidyFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideFrame (At)
open SlideInstall (Local Data)

theorem seqBefore {D P Q S} (xs : List Text) (t : Text)
    (f : SlideSteps.Fragment (seqs xs) D P Q) (g : SlideSteps.Fragment t D Q S) :
    SlideSteps.Fragment (SlideLink.before xs t) D P S := by
  obtain ⟨b,run⟩ := f.seq g
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,k,st,bd,fr,result⟩ := run w fit u h
  exact ⟨v,k,SlideLink.steps xs t st,bd,fr,result⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidyFrame
