import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Code

/-! # Exact remaining obligation for the second layout

Same shape as `Terminal.Remaining`, for `V2.code`. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main

def budgetSearch (s : Image) : Text :=
  .seq prepareBudget
    (.seq (s.base.image.call Main.Site.reportBudget (s.base.image.text Main.Site.reportBudget.child))
      receiveBudget)

def updateInvoke (s : Image) : Text :=
  .seq prepareUpdate (.seq (Image.call .reportUpdate s.candidateText) receiveUpdate)

def livePart (s : Image) : Text :=
  Main.Image.whenLive (.seq terminalReport (Main.Image.whenLive (updateInvoke s)))

def loopBody (s : Image) : Text :=
  .seq terminalQuery (.seq (budgetSearch s) (.seq (livePart s) terminalNext))

def installedText (s : Image) : Text :=
  .seq terminalStart (.seq (.whilePos 4 (loopBody s)) terminalEnd)

theorem text_installed (s : Image) (h : code.Installed s) :
    s.text .terminalCollect = installedText s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  show s.terminalText = _
  unfold Image.terminalText Image.search Image.invoke
  rw [h1, h2, h3, h4, h5, h6, h7 _, h8, h9]
  rfl

structure Remaining where
  row : ∀ s : Image, code.Installed s → Covers s.prices need → ResourceBounds s.prices s.base →
    s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver .reportBudget →
    s.CallAt .reportUpdate → s.LocalRow .terminalCollect (installedText s)

def Remaining.export (R : Remaining) : TerminalExport where
  code := code
  need := need
  row s inst paid bounds budget update :=
    s.install (text_installed s inst) (R.row s inst paid bounds budget update)

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
