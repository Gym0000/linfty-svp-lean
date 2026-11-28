import LinftySVP.WordRAM.CompilerBackend

/-! # Whole-program laws through the constructed backend's public projections -/

-- Check each transport theorem before elaborating its concrete application.
set_option Elab.async false

noncomputable section

namespace LinftySVP.WordRAM

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.Lib.Binary.Machine

theorem Backend.run_boundary {α : Type*} {transition : α → PMF α}
    (b : Backend α transition) (n : ℕ) (s : State) (hs : b.boundary s)
    (hh : ∀ z ∈ (b.segments n s).support, z.2.halted = true)
    (t : State) (ht : t ∈ (W.run b.wordSize b.program (n * b.maxSteps) s).support) :
    b.boundary t := by
  rw [b.run_eq_segments_of_halted n s hs hh] at ht
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  exact b.segments_boundary n s hs z hz

theorem IntegerBackend.run_memory_boundary (P : Algorithm.Program) (b : IntegerBackend P)
    (initial : Algorithm.State) (steps : ℕ) (s : State)
    (hs : b.backend.boundary s) (hd : b.backend.decode s = Source.normalize P initial)
    (hh : ∀ t ∈ (Algorithm.run P steps initial).support, t.halted = true) :
    ((W.run b.backend.wordSize b.backend.program (steps * b.backend.maxSteps) s).map
      (fun t => (b.backend.decode t).mem) =
      (Algorithm.run P steps initial).map (fun t => t.mem)) ∧
      ∀ t ∈ (W.run b.backend.wordSize b.backend.program (steps * b.backend.maxSteps) s).support,
        b.backend.boundary t ∧ t.halted = true ∧
          t.time ≤ s.time + steps * b.backend.maxSteps ∧
          t.peak ≤ max s.peak (b.backend.wordSize * b.backend.capacity) := by
  have hhalt := b.source_halted steps s initial hs hd hh
  refine ⟨b.output_law steps s initial hs hd hh (fun _ m => m), ?_⟩
  intro t ht
  exact ⟨b.backend.run_boundary steps s hs hhalt t ht,
    b.backend.run_resources steps s hs hhalt t ht⟩

theorem IntegerBackend.run_transport (P : Algorithm.Program) (b : IntegerBackend P)
    (initial : Algorithm.State) (steps w budget capacity : ℕ) (C : W.Program)
    (observe : State → Algorithm.Memory) (boundary : State → Prop)
    (hword : b.backend.wordSize = w) (hprog : b.backend.program = C)
    (hbudget : b.backend.maxSteps = budget)
    (hobserve : (fun t => (b.backend.decode t).mem) = observe)
    (hcap : b.backend.capacity = capacity) (hbound : b.backend.boundary = boundary)
    (s : State) (hs : b.backend.boundary s)
    (hd : b.backend.decode s = Source.normalize P initial)
    (hh : ∀ t ∈ (Algorithm.run P steps initial).support, t.halted = true) :
    ((W.run w C (steps * budget) s).map observe =
      (Algorithm.run P steps initial).map (fun t => t.mem)) ∧
      ∀ t ∈ (W.run w C (steps * budget) s).support,
        boundary t ∧ t.halted = true ∧ t.time ≤ s.time + steps * budget ∧
          t.peak ≤ max s.peak (w * capacity) := by
  have h := IntegerBackend.run_memory_boundary P b initial steps s hs hd hh
  rw [hword, hprog, hbudget, hobserve, hcap, hbound] at h
  exact h

namespace Compiler

theorem backend_initial_boundary (P : SourceProgram) (initial : Algorithm.State)
    (steps cells L initialDigits capacity : ℕ) (b : IntegerBackend P)
    (hbound : b.backend.boundary = Boundary P (Source.normalize P initial)
      steps cells L initialDigits capacity)
    (s : State) (hr : Represents P cells (Source.normalize P initial) s)
    (hm : usedCells s.mem ≤ capacity) (hf : s.mem (ar 112) ≤ initialDigits) :
    b.backend.boundary s := by
  rw [hbound]
  exact initial_boundary P _ steps cells L initialDigits capacity s hr hm hf

theorem backend_initial_decode (P : SourceProgram) (initial : Algorithm.State)
    (cells : ℕ) (b : IntegerBackend P) (hdecode : b.backend.decode = decodeState cells)
    (s : State) (hr : Represents P cells (Source.normalize P initial) s) :
    b.backend.decode s = Source.normalize P initial := by
  rw [hdecode]
  exact hr.decode P cells _ s

theorem backend_observation (P : SourceProgram) (cells : ℕ) (b : IntegerBackend P)
    (hdecode : b.backend.decode = decodeState cells) :
    (fun t => (b.backend.decode t).mem) =
      (fun t => Memory.decode tableBase cells t.mem) :=
  congrArg (fun decode : State → Source.Configuration => fun t => (decode t).mem) hdecode

/-- Keep the concrete dispatcher's implementation out of the kernel's
projection transport. Every equality below is a public projection theorem. -/
theorem run_of_backend_projections (P : SourceProgram) (initial : Algorithm.State)
    (steps cells L initialDigits w : ℕ) (b : IntegerBackend P)
    (hword : b.backend.wordSize = w) (hprog : b.backend.program = program P)
    (hbudget : b.backend.maxSteps = timeAllowance L)
    (hdecode : b.backend.decode = decodeState cells)
    (hcap : b.backend.capacity = arenaCapacity cells initialDigits steps L)
    (hbound : b.backend.boundary = Boundary P (Source.normalize P initial)
      steps cells L initialDigits (arenaCapacity cells initialDigits steps L))
    (hh : ∀ t ∈ (Algorithm.run P steps initial).support, t.halted = true)
    (s : State) (hr : Represents P cells (Source.normalize P initial) s)
    (hm : usedCells s.mem ≤ arenaCapacity cells initialDigits steps L)
    (hf : s.mem (ar 112) ≤ initialDigits) :
    ((W.run w (program P) (steps * timeAllowance L) s).map
      (fun t => Memory.decode tableBase cells t.mem) =
      (Algorithm.run P steps initial).map (fun t => t.mem)) ∧
      ∀ t ∈ (W.run w (program P) (steps * timeAllowance L) s).support,
        Boundary P (Source.normalize P initial) steps cells L initialDigits
          (arenaCapacity cells initialDigits steps L) t ∧
        t.halted = true ∧ t.time ≤ s.time + steps * timeAllowance L ∧
          t.peak ≤ max s.peak (w * arenaCapacity cells initialDigits steps L) := by
  exact IntegerBackend.run_transport P b initial steps w (timeAllowance L)
    (arenaCapacity cells initialDigits steps L) (program P)
    (fun t => Memory.decode tableBase cells t.mem)
    (Boundary P (Source.normalize P initial) steps cells L initialDigits
      (arenaCapacity cells initialDigits steps L))
    hword hprog hbudget (backend_observation P cells b hdecode) hcap hbound s
    (backend_initial_boundary P initial steps cells L initialDigits _ b hbound s hr hm hf)
    (backend_initial_decode P initial cells b hdecode s hr) hh

theorem compiled_run (P : SourceProgram) (initial : Algorithm.State)
    (steps cells L initialDigits w : ℕ)
    (hb : SourceBounds P (Source.normalize P initial) steps cells L)
    (hh : ∀ t ∈ (Algorithm.run P steps initial).support, t.halted = true)
    (hw : requiredWidth (program P) (arenaCapacity cells initialDigits steps L) ≤ w)
    (s : State) (hr : Represents P cells (Source.normalize P initial) s)
    (hm : usedCells s.mem ≤ arenaCapacity cells initialDigits steps L)
    (hf : s.mem (ar 112) ≤ initialDigits) :
    ((W.run w (program P) (steps * timeAllowance L) s).map
      (fun t => Memory.decode tableBase cells t.mem) =
      (Algorithm.run P steps initial).map (fun t => t.mem)) ∧
      ∀ t ∈ (W.run w (program P) (steps * timeAllowance L) s).support,
        Boundary P (Source.normalize P initial) steps cells L initialDigits
          (arenaCapacity cells initialDigits steps L) t ∧
        t.halted = true ∧ t.time ≤ s.time + steps * timeAllowance L ∧
          t.peak ≤ max s.peak (w * arenaCapacity cells initialDigits steps L) :=
  run_of_backend_projections P initial steps cells L initialDigits w
    (integerBackend P initial steps cells L initialDigits w hb hh hw)
    (integerBackend_wordSize P initial steps cells L initialDigits w hb hh hw)
    (integerBackend_program P initial steps cells L initialDigits w hb hh hw)
    (integerBackend_maxSteps P initial steps cells L initialDigits w hb hh hw)
    (integerBackend_decode P initial steps cells L initialDigits w hb hh hw)
    (integerBackend_capacity P initial steps cells L initialDigits w hb hh hw)
    (integerBackend_boundary P initial steps cells L initialDigits w hb hh hw)
    hh s hr hm hf

end Compiler
end LinftySVP.WordRAM
