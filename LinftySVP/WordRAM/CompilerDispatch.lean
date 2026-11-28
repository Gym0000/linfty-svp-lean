import LinftySVP.WordRAM.CompilerStep

/-! # Closing the source-prefix and physical-allocation invariant

The finite horizon is source-side proof metadata. No target instruction reads
the source step count. A halted boundary is absorbing, so all prefixes share
one fixed program, one physical capacity and one stopping kernel.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.Lib.Binary.Machine

attribute [local instance] Classical.propDecidable

def Boundary (P : SourceProgram) (initial : Source.Configuration)
    (steps cells L initialDigits capacity : ℕ) (s : State) : Prop :=
  Represents P cells (decodeState cells s) s ∧ usedCells s.mem ≤ capacity ∧
    ∃ k ≤ steps, decodeState cells s ∈ (Source.run P k initial).support ∧
      s.mem (ar 112) ≤ initialDigits + k * allocationAllowance L

theorem initial_boundary (P : SourceProgram) (initial : Source.Configuration)
    (steps cells L initialDigits capacity : ℕ) (s : State)
    (hr : Represents P cells initial s) (hm : usedCells s.mem ≤ capacity)
    (hf : s.mem (ar 112) ≤ initialDigits) :
    Boundary P initial steps cells L initialDigits capacity s := by
  have hd := hr.decode P cells initial s
  refine ⟨?_, hm, 0, Nat.zero_le _, ?_, ?_⟩
  · rw [hd]
    exact hr
  · rw [hd]
    exact Source.initial_support P initial
  · simpa using hf

theorem boundary_inputs (P : SourceProgram) (initial : Source.Configuration)
    (steps cells L initialDigits w : ℕ)
    (hb : SourceBounds P initial steps cells L)
    (hh : ∀ t ∈ (Source.run P steps initial).support, t.halted = true)
    (hw : requiredWidth (program P) (arenaCapacity cells initialDigits steps L) ≤ w)
    (hpc : P.length < 2 ^ w) (s : State)
    (hs : Boundary P initial steps cells L initialDigits
      (arenaCapacity cells initialDigits steps L) s)
    (ha : s.halted = false) :
    StepInputs P cells L w (arenaCapacity cells initialDigits steps L) (decodeState cells s) s := by
  obtain ⟨hr, hm, k, hk, hsource, hf⟩ := hs
  have hactive : (decodeState cells s).halted = false := ha
  have hlt := source_active_before_horizon P initial (decodeState cells s) steps k hk
    hsource hactive hh
  exact ⟨hr, hactive, hb.instruction k hlt _ hsource hactive, hm,
    arena_registers .., arena_table .., arena_step cells initialDigits steps L k _ hlt hf,
    capacity_fits _ _ hw, hpc⟩

private def stopped (P : SourceProgram) (cells L w capacity : ℕ)
    (build : ∀ source s, StepInputs P cells L w capacity source s →
      StepWitness P cells L w capacity source s) (s : State) : PMF (ℕ × State) :=
  if hi : StepInputs P cells L w capacity (decodeState cells s) s then
    (build _ s hi).law else PMF.pure (0, s)

private theorem stopped_active (P : SourceProgram) (cells L w capacity : ℕ)
    (build : ∀ source s, StepInputs P cells L w capacity source s →
      StepWitness P cells L w capacity source s) (s : State)
    (hi : StepInputs P cells L w capacity (decodeState cells s) s) :
    stopped P cells L w capacity build s = (build _ s hi).law := by
  simp only [stopped, hi, ↓reduceDIte]

private theorem stopped_halted (P : SourceProgram) (cells L w capacity : ℕ)
    (build : ∀ source s, StepInputs P cells L w capacity source s →
      StepWitness P cells L w capacity source s) (s : State) (hh : s.halted = true) :
    stopped P cells L w capacity build s = PMF.pure (0, s) := by
  have hn : ¬ StepInputs P cells L w capacity (decodeState cells s) s := by
    intro h
    have ha := h.active
    change s.halted = false at ha
    simp [hh] at ha
  simp only [stopped, hn, ↓reduceDIte]

/-- Internal assembly theorem. The public constructor below supplies the
proved opcode dispatcher; clients never supply a target simulation law. -/
def assembleBackend (P : SourceProgram) (initial : Source.Configuration)
    (steps cells L initialDigits w : ℕ)
    (hb : SourceBounds P initial steps cells L)
    (hh : ∀ t ∈ (Source.run P steps initial).support, t.halted = true)
    (hw : requiredWidth (program P) (arenaCapacity cells initialDigits steps L) ≤ w)
    (hpc : P.length < 2 ^ w)
    (build : ∀ source s,
      StepInputs P cells L w (arenaCapacity cells initialDigits steps L) source s →
      StepWitness P cells L w (arenaCapacity cells initialDigits steps L) source s) :
    IntegerBackend P where
  backend := {
    wordSize := w
    program := program P
    oracleFree := program_oracleFree P
    decode := decodeState cells
    boundary := Boundary P initial steps cells L initialDigits
      (arenaCapacity cells initialDigits steps L)
    capacity := arenaCapacity cells initialDigits steps L
    maxSteps := timeAllowance L
    segment := stopped P cells L w _ build
    segment_steps := by
      intro s hs z hz
      cases ha : s.halted with
      | true =>
        rw [stopped_halted _ _ _ _ _ _ _ ha] at hz
        have he := (PMF.mem_support_pure_iff _ _).mp hz
        subst z
        exact Nat.zero_le _
      | false =>
        have hi := boundary_inputs P initial steps cells L initialDigits w hb hh hw hpc s hs ha
        rw [stopped_active _ _ _ _ _ _ _ hi] at hz
        exact (build _ s hi).within z hz
    segment_boundary := by
      intro s hs z hz
      cases ha : s.halted with
      | true =>
        rw [stopped_halted _ _ _ _ _ _ _ ha] at hz
        have he := (PMF.mem_support_pure_iff _ _).mp hz
        subst z
        exact hs
      | false =>
        have hi := boundary_inputs P initial steps cells L initialDigits w hb hh hw hpc s hs ha
        rw [stopped_active _ _ _ _ _ _ _ hi] at hz
        let c := build _ s hi
        obtain ⟨hr, hm, k, hk, hsource, hf⟩ := hs
        have hlt := source_active_before_horizon P initial (decodeState cells s) steps k hk
          hsource ha hh
        have hout : decodeState cells z.2 ∈ (Source.step P (decodeState cells s)).support := by
          rw [← c.source_law]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
        exact ⟨c.represents z hz, c.live z hz, k + 1, by omega,
          Source.run_step_support P k initial _ _ hsource hout,
          frontier_step_bound initialDigits k L _ _ hf (c.frontier z hz)⟩
    segment_law := by
      intro s hs
      cases ha : s.halted with
      | true => simp [stopped_halted _ _ _ _ _ _ _ ha, Source.step, decodeState, ha,
          PMF.pure_map]
      | false =>
        have hi := boundary_inputs P initial steps cells L initialDigits w hb hh hw hpc s hs ha
        rw [stopped_active _ _ _ _ _ _ _ hi]
        exact (build _ s hi).source_law
    segment_time := by
      intro s hs z hz
      cases ha : s.halted with
      | true =>
        rw [stopped_halted _ _ _ _ _ _ _ ha] at hz
        have he := (PMF.mem_support_pure_iff _ _).mp hz
        subst z
        simp
      | false =>
        have hi := boundary_inputs P initial steps cells L initialDigits w hb hh hw hpc s hs ha
        rw [stopped_active _ _ _ _ _ _ _ hi] at hz
        exact (build _ s hi).time z hz
    segment_peak := by
      intro s hs z hz
      cases ha : s.halted with
      | true =>
        rw [stopped_halted _ _ _ _ _ _ _ ha] at hz
        have he := (PMF.mem_support_pure_iff _ _).mp hz
        subst z
        exact le_max_left _ _
      | false =>
        have hi := boundary_inputs P initial steps cells L initialDigits w hb hh hw hpc s hs ha
        rw [stopped_active _ _ _ _ _ _ _ hi] at hz
        exact (build _ s hi).peak z hz
    segment_correct := by
      intro s hs fuel hf
      cases ha : s.halted with
      | true => simp only [stopped_halted _ _ _ _ _ _ _ ha, PMF.pure_bind, Nat.sub_zero]
      | false =>
        have hi := boundary_inputs P initial steps cells L initialDigits w hb hh hw hpc s hs ha
        rw [stopped_active _ _ _ _ _ _ _ hi]
        exact (build _ s hi).correct fuel hf }
  halted := by intros; rfl

end LinftySVP.WordRAM.Compiler
