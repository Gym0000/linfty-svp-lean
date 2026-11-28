import LinftySVP.Layered.Impl.Build.Sim

/-! Shared export types for component owners. This module imports only
the frozen machine interface and its canonical stopping construction. -/

noncomputable section
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl.Kit Impl.Compose

abbrev Local (s : Image) (i : Id) (row : SlotCert s i) :=
  CodeRefines (s := s) (i := i) (t := s.text i) row

abbrev AtSelected (s : Image) (i : Id) (row : SlotCert s i) :=
  Local s i row s.reduction s.smallSolver

abbrev SelectedCall (s : Image) (site : Site) := s.CallAt s.reduction s.smallSolver site

theorem installLocal {s : Image} {i : Id} {t : Text} (ht : s.text i = t)
    (c : CodeCert s i t) {r sm} (h : CodeRefines c r sm) :
    Local s i (install ht c) r sm := by
  subst t
  exact h

/-- The same physical entry for every selector. Availability (in particular
node reachability) may still depend on the reduction. -/
theorem entry_eq (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) {i : Id} (q : Request a i) :
    (protocol r sm a w q).entry = (s.port a w q).entry := by
  funext m
  cases q <;> simp only [Image.port, protocol, Protocol.entry, fixed, wireAt, wire, resultPort]

/-- One fuel for every memory representing this request, chosen before L.
A request available under *any* reduction is included. -/
def Terminates (s : Image) (i : Id) : Prop :=
  ∀ a w (q : Request a i), (∃ r, s.available r q w) →
    ∃ K, Halts ctl (lowered (s.text i)) (s.port a w q).entry K

private theorem haltsAt {s : Image} {i : Id} (t : Terminates s i)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input) (w : Window)
    (q : Request a i) (hc : s.available r q w) :
    Halts ctl (lowered (s.text i)) (protocol r sm a w q).entry (t a w q ⟨r, hc⟩).choose :=
  Eq.mpr (congrArg (fun pre => Halts ctl (lowered (s.text i)) pre (t a w q ⟨r, hc⟩).choose)
    (entry_eq s r sm a w q)) (t a w q ⟨r, hc⟩).choose_spec

def canonicalRow {s : Image} {i : Id} (t : Terminates s i) : SlotCert s i :=
  fun r sm a w q hc => ⟨canon (haltsAt t r sm a w q hc), (t a w q ⟨r, hc⟩).choose, fun _ _ => le_rfl⟩

/-- Accept an owner's bounded row, including one built with its own fuel type. -/
theorem terminatesOfRow (s : Image) (i : Id) (row : SlotCert s i) : Terminates s i := by
  rintro a w q ⟨r, hc⟩
  let c := row r s.smallSolver a w q hc
  refine ⟨c.ceiling, ?_⟩
  rw [← entry_eq s r s.smallSolver a w q]
  exact Halts.ofReturning c.exec c.bounded

/-- Reuse a local owner proof for the assembly's canonical row. The live
simulation and the canonical stopped law also cover initially halted inputs. -/
theorem canonicalLocal (s : Image) (i : Id) (t : Terminates s i) (row : SlotCert s i)
    {r : Reduction} {sm : SmallSolution s.cutoff.value} (localProof : Local s i row r sm) :
    Local s i (canonicalRow t) r sm := by
  intro a w q hc L hL
  have sub := localProof a w q hc L hL
  exact Sim.toRefines (haltsAt t r sm a w q hc) sub.valid sub.unique
    (fun x st F hs live => Sim.ofRefines sub x st F hs live)

end LinftySVP.Layered.Main.Assembly
