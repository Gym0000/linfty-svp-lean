import LinftySVP.Layered.Enumeration.Impl.Collect.Update

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

/-- Physical fragments still required by the installed candidate row. -/
structure Remaining : Prop where
  seed : ∀ s : Image, Covers s.prices needCandidate → SeedSteps s
  prepare : PrepareCore
  accept : AcceptCore

/-- The remaining fragments give the frozen export for every installed image. -/
def collectExportOf (remaining : Remaining) : CollectExport where
  code := collectCode
  needCheck := needCheck
  needCandidate := needCandidate
  checkRow := checkRow
  candidateRow s installed covered resources call :=
    candidateRowOf s installed covered resources (remaining.seed s covered)
      (updateBody_usim s installed covered resources call remaining.prepare remaining.accept)

end LinftySVP.Layered.Enumeration.Impl.Collect
