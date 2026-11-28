import LinftySVP.WordRAM.CompilerDispatch
import LinftySVP.WordRAM.CompilerDeterministicStep
import LinftySVP.WordRAM.CompilerRandomStep

/-! # The constructed whole-program integer backend

The code is exactly `Compiler.program P`. Every opcode, explicit halt and EOF
uses the same stopping certificate. The source's all-path bounds establish the
closed capacity invariant; no target simulation premise is exposed to clients.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.Lib.Binary.Machine

@[irreducible] def stepWitness (P : SourceProgram) (cells L w capacity : ℕ)
    (source : Source.Configuration) (s : State)
    (hi : StepInputs P cells L w capacity source s) :
    StepWitness P cells L w capacity source s := by
  classical
  by_cases hr : ∃ d, P[source.pc]? = some (.randBit d)
  · exact random_step P cells L w capacity source s hi (Classical.choose hr)
      (Classical.choose_spec hr)
  · exact deterministicStep P cells L w capacity source s hi (by
      intro d he
      exact hr ⟨d, he⟩)

/-- The compiled backend is constructed from source-only obligations: local
operand widths, actual address ranges and all-path source termination. Width
and capacity are physical parameters, not additional simulation assumptions. -/
private def integerBackendImpl (P : SourceProgram) (initial : Algorithm.State)
    (steps cells L initialDigits w : ℕ)
    (hb : SourceBounds P (Source.normalize P initial) steps cells L)
    (hh : ∀ t ∈ (Algorithm.run P steps initial).support, t.halted = true)
    (hw : requiredWidth (program P) (arenaCapacity cells initialDigits steps L) ≤ w) :
    IntegerBackend P :=
  assembleBackend P (Source.normalize P initial) steps cells L initialDigits w hb
    (source_halted_of_algorithm P initial steps hh) hw
    (source_pc_word P _ P.length w hw le_rfl) (stepWitness P cells L w _)

private structure BackendImage (P : SourceProgram) (initial : Algorithm.State)
    (steps cells L initialDigits w : ℕ) where
  value : IntegerBackend P
  code : value.backend.program = program P
  width : value.backend.wordSize = w
  observation : value.backend.decode = decodeState cells
  invariant : value.backend.boundary = Boundary P (Source.normalize P initial) steps cells L initialDigits
    (arenaCapacity cells initialDigits steps L)
  space : value.backend.capacity = arenaCapacity cells initialDigits steps L
  work : value.backend.maxSteps = timeAllowance L

/-- A proved implementation capsule keeps kernel projection transport from
normalizing the complete arithmetic proof. Its body is checked by Lean. -/
private opaque backendImage (P : SourceProgram) (initial : Algorithm.State)
    (steps cells L initialDigits w : ℕ)
    (hb : SourceBounds P (Source.normalize P initial) steps cells L)
    (hh : ∀ t ∈ (Algorithm.run P steps initial).support, t.halted = true)
    (hw : requiredWidth (program P) (arenaCapacity cells initialDigits steps L) ≤ w) :
    BackendImage P initial steps cells L initialDigits w :=
  ⟨integerBackendImpl P initial steps cells L initialDigits w hb hh hw,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

def integerBackend (P : SourceProgram) (initial : Algorithm.State)
    (steps cells L initialDigits w : ℕ)
    (hb : SourceBounds P (Source.normalize P initial) steps cells L)
    (hh : ∀ t ∈ (Algorithm.run P steps initial).support, t.halted = true)
    (hw : requiredWidth (program P) (arenaCapacity cells initialDigits steps L) ≤ w) :
    IntegerBackend P :=
  (backendImage P initial steps cells L initialDigits w hb hh hw).value

theorem integerBackend_program (P : SourceProgram) (initial : Algorithm.State)
    (steps cells L initialDigits w : ℕ)
    (hb : SourceBounds P (Source.normalize P initial) steps cells L)
    (hh : ∀ t ∈ (Algorithm.run P steps initial).support, t.halted = true)
    (hw : requiredWidth (program P) (arenaCapacity cells initialDigits steps L) ≤ w) :
    (integerBackend P initial steps cells L initialDigits w hb hh hw).backend.program = program P :=
  (backendImage P initial steps cells L initialDigits w hb hh hw).code

section Projections

variable (P : SourceProgram) (initial : Algorithm.State) (steps cells L initialDigits w : ℕ)
  (hb : SourceBounds P (Source.normalize P initial) steps cells L)
  (hh : ∀ t ∈ (Algorithm.run P steps initial).support, t.halted = true)
  (hw : requiredWidth (program P) (arenaCapacity cells initialDigits steps L) ≤ w)

theorem integerBackend_wordSize :
    (integerBackend P initial steps cells L initialDigits w hb hh hw).backend.wordSize = w :=
  (backendImage P initial steps cells L initialDigits w hb hh hw).width
theorem integerBackend_decode :
    (integerBackend P initial steps cells L initialDigits w hb hh hw).backend.decode = decodeState cells :=
  (backendImage P initial steps cells L initialDigits w hb hh hw).observation
theorem integerBackend_boundary :
    (integerBackend P initial steps cells L initialDigits w hb hh hw).backend.boundary =
      Boundary P (Source.normalize P initial) steps cells L initialDigits
        (arenaCapacity cells initialDigits steps L) :=
  (backendImage P initial steps cells L initialDigits w hb hh hw).invariant
theorem integerBackend_capacity :
    (integerBackend P initial steps cells L initialDigits w hb hh hw).backend.capacity =
      arenaCapacity cells initialDigits steps L :=
  (backendImage P initial steps cells L initialDigits w hb hh hw).space
theorem integerBackend_maxSteps :
    (integerBackend P initial steps cells L initialDigits w hb hh hw).backend.maxSteps = timeAllowance L :=
  (backendImage P initial steps cells L initialDigits w hb hh hw).work

end Projections

attribute [irreducible] integerBackend

end LinftySVP.WordRAM.Compiler
