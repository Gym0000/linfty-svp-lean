import LinftySVP.WordRAM.CompilerLayout
import LinftySVP.WordRAM.CompilerInvariant

/-! # A unique source-state observation at represented instruction boundaries

This observation is fixed by the physical descriptor layout and native source
PC. Its representation theorem rules out choosing a source transition by
looking at a target run. No serialization cost is assigned to this mathematical
observation; actual input/output ABI procedures must be provided separately.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary.Machine

def decodeState (cells : ℕ) (s : State) : Source.Configuration :=
  ⟨s.mem (ar sourcePC), Memory.decode tableBase cells s.mem, s.halted⟩

structure Represents (P : SourceProgram) (cells : ℕ) (source : Source.Configuration)
    (s : State) : Prop where
  memory : MemoryInvariant cells source.mem s.mem
  native_pc : s.mem (ar sourcePC) = source.pc
  pc_bound : source.pc ≤ P.length
  physical_pc : s.pc = label P source.pc
  halted : s.halted = source.halted

theorem Represents.decode (P : SourceProgram) (cells : ℕ) (source : Source.Configuration)
    (s : State) (h : Represents P cells source s) : decodeState cells s = source := by
  cases source
  simp only [decodeState, h.native_pc, h.memory.table.decode, h.halted]

end LinftySVP.WordRAM.Compiler
