import LinftySVP.Layered.Assembly.Final
import LinftySVP.Layered.Impl.Terminal.AssemblySimulation

/-! Final assembly with the installed C10 proofs and the C5 kernel as input. -/

noncomputable section
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit

open private Round4.adapters Round4.terminalInstalled
  from LinftySVP.Layered.Assembly.Integrated4

section TerminalFields

variable (pc : PendingCode₄)
local notation "S" => image₄ pc

/-- The installed terminal halts on each available nonempty request for any selectors. -/
theorem terminalTerminates₄ :
    SelectedCall S .reportBudget → SelectedCall S .reportUpdate →
      Terminal.Component.NonemptyHalts S :=
  Terminal.terminalTerminatesInstalled S (Round4.terminalInstalled pc) (Round4.adapters pc) rfl rfl

/-- Use the same uniform fuel at each selector pair of the final certificate table. -/
theorem terminalTerminatesAt₄ :
    SelectedCall S .reportBudget → SelectedCall S .reportUpdate → (S).ForSpecs (NonemptyHaltsAt S) := by
  intro budget update r sm _ _
  exact terminalTerminates₄ pc budget update r sm

theorem terminalSim₄ :
    (S).ForSpecs fun r sm => GridGeometry r → ReportWordsBound r →
      (S).CallAt r sm .reportBudget → (S).CallAt r sm .reportUpdate →
        Terminal.Component.NonemptySim S r sm :=
  Terminal.terminalSimInstalled S (Round4.terminalInstalled pc) (Round4.adapters pc) rfl rfl

end TerminalFields

/-- Compile the fixed assembly with the supplied C5 text in the reduction slot. -/
def programOfC5 (reduceBasis : Text) : Program :=
  compileWith ctl (lowered (image₄ (PendingCode₄.mk reduceBasis)).source)

/-- Every choice of certificates and proofs for the same C5 text yields this program. -/
theorem program_obligations₆_eq_programOfC5 (pc : PendingCode₄) (h : PendingKernels₆ pc) :
    program (obligations₆ pc h) = programOfC5 pc.reduceBasis :=
  program_obligations₆ pc h

variable (reduceBasis : Text)
local notation "S" => image₄ (PendingCode₄.mk reduceBasis)

/-- The specification of the concrete compiled program, given the C5 row and refinement. -/
theorem main_of_C5 (row : SlotCert S .reduceBasis) (refines : AtSelected S .reduceBasis row) :
    InfinitySVPSpec (programOfC5 reduceBasis) := by
  let pc := PendingCode₄.mk reduceBasis
  let kernels : PendingKernels₆ pc :=
    ⟨row, refines, terminalTerminatesAt₄ pc, terminalSim₄ pc⟩
  exact program_obligations₆_eq_programOfC5 pc kernels ▸ main_assembled₆ pc kernels

end LinftySVP.Layered.Main.Assembly
