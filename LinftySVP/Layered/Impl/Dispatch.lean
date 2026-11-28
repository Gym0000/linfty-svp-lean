import LinftySVP.Layered.Impl.Dispatch.Run
import LinftySVP.Layered.Impl.AdaptersReadback
import LinftySVP.Layered.Assembly.RowContract

/-! C14 dispatch at the installed cutoff two. The canonical row is the one
used by the conditional assembly, and its local refinement takes the
large and small call contracts in the frozen order. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Dispatch
open Algorithm Structured Model Kit Compose
open Assembly (SelectedCall Local canonicalRow)

abbrev Terminates (s : Image) := Assembly.Terminates s .dispatch

theorem terminates (s : Image) (own : Installed s) (cutoff : s.cutoff.value = 2) :
    SelectedCall s .largeSolver → SelectedCall s .smallSolver → Terminates s := by
  intro large smallCall a w q available
  cases q
  obtain ⟨_,hp⟩ := available
  have root : w = rootWindow a := hp.1.1
  subst w
  have selected : s.available s.reduction (request a) (rootWindow a) :=
    ⟨(root_callables s.reduction a).2.2.2.1,by intro e; cases e⟩
  exact dispatch_stops s own cutoff large smallCall selected (seeded_sized a)

def certificate (s : Image) (t : Terminates s) : SlotCert s .dispatch :=
  canonicalRow t

theorem codeRefines (s : Image) (own : Installed s) (cutoff : s.cutoff.value = 2) :
    ∀ t : Assembly.Terminates s .dispatch, s.ForSpecs fun r sm =>
      s.CallAt r sm .largeSolver → s.CallAt r sm .smallSolver → Local s .dispatch (canonicalRow t) r sm := by
  intro t r sm _ smallSpec large smallCall a w q hc L hl
  cases q
  unfold Contract canonicalRow
  simp only [protocol,resultPort]
  apply Sim.toRefines
  · intro _ _ h
    exact ⟨(),h⟩
  · intro v m h
    exact Adapters.readCandidate_of_packet a w m v (packet_unique w _ m h)
  · intro _ st _ h live
    exact dispatch_sim s own cutoff smallSpec large smallCall hc hl st h live

end LinftySVP.Layered.Main.Impl.Dispatch
