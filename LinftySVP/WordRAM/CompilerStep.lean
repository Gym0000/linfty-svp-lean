import LinftySVP.WordRAM.CompilerCapacity
import LinftySVP.WordRAM.Transfer

/-! # A stopping certificate for one instruction of the assembled program

This is an internal construction record. Its continuation equality concerns
the actual assembled text, and its source law is the independently defined
integer RAM transition. The complete dispatcher constructs this record for
every opcode; algorithm clients provide only source bounds.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.Lib.Binary.Machine

structure StepInputs (P : SourceProgram) (cells L w capacity : ℕ)
    (source : Source.Configuration) (s : State) : Prop where
  representation : Represents P cells source s
  active : source.halted = false
  bounds : ∀ i, P[source.pc]? = some i → InstructionBounds cells L source.mem i
  live : usedCells s.mem ≤ capacity
  registers : ar 751 < capacity
  table : 3 * (tableBase + 4 * cells) ≤ capacity
  arena : 3 * (s.mem (ar 112) + allocationAllowance L) ≤ capacity
  words : capacity < 2 ^ w
  source_pc : P.length < 2 ^ w

structure StepWitness (P : SourceProgram) (cells L w capacity : ℕ)
    (source : Source.Configuration) (s : State) where
  law : PMF (ℕ × State)
  within : ∀ z ∈ law.support, z.1 ≤ timeAllowance L
  represents : ∀ z ∈ law.support,
    Represents P cells (decodeState cells z.2) z.2
  live : ∀ z ∈ law.support, usedCells z.2.mem ≤ capacity
  frontier : ∀ z ∈ law.support,
    z.2.mem (ar 112) ≤ s.mem (ar 112) + allocationAllowance L
  source_law : law.map (fun z => decodeState cells z.2) = Source.step P source
  time : ∀ z ∈ law.support, z.2.time = s.time + z.1
  peak : ∀ z ∈ law.support, z.2.peak ≤ max s.peak (w * capacity)
  correct : ∀ fuel, timeAllowance L ≤ fuel →
    run w (program P) fuel s = law.bind (fun z => run w (program P) (fuel - z.1) z.2)

end LinftySVP.WordRAM.Compiler
