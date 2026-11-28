import LinftySVP.Layered.Enumeration.Impl.Collect.SeedJournalProof
import LinftySVP.Layered.Enumeration.Impl.Collect.PrepareIO
import LinftySVP.Layered.Enumeration.Impl.Collect.AcceptTail

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

/-- Complete physical export for the collect component (`checkCoordinates` and `candidateSet`). -/
def collectExport : CollectExport :=
  collectExportOfWrites ⟨seedJournalSteps, prepareCopySteps, acceptTailSteps⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
