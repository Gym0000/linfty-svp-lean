import LinftySVP.WordRAM.CompilerStep
import LinftySVP.WordRAM.CompilerDeterministic

/-! # Every deterministic opcode in the shared stopped execution

Each witness below runs the assembled target program and establishes the
independent source transition. The same construction covers explicit halt
and the charged target halt placed after the source code.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def stepWitnessOfRun (P : SourceProgram) (cells L w capacity : ℕ)
    (source target : Source.Configuration) (s t : State) (n : ℕ)
    (hn : n ≤ timeAllowance L) (hrun : run w (program P) n s = PMF.pure t)
    (hr : Represents P cells target t) (hsource : Source.step P source = PMF.pure target)
    (hlive : usedCells t.mem ≤ capacity)
    (hfrontier : t.mem (ar 112) ≤ s.mem (ar 112) + allocationAllowance L)
    (htime : t.time = s.time + n) (hpeak : t.peak ≤ max s.peak (w * capacity)) :
    StepWitness P cells L w capacity source s where
  law := PMF.pure (n, t)
  within z hz := by obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact hn
  represents z hz := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    rw [hr.decode]
    exact hr
  live z hz := by obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact hlive
  frontier z hz := by obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact hfrontier
  source_law := by rw [PMF.pure_map, hr.decode, hsource]
  time z hz := by obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact htime
  peak z hz := by obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact hpeak
  correct fuel hf := by
    simp only [PMF.pure_bind]
    have hnf : n ≤ fuel := hn.trans hf
    change runO w noOracle (program P) fuel s = runO w noOracle (program P) (fuel - n) t
    conv_lhs => rw [show fuel = n + (fuel - n) by omega, runO_add]
    change (run w (program P) n s).bind (run w (program P) (fuel - n)) = _
    rw [hrun, PMF.pure_bind]
    rfl

def stepWitnessOfTrace (P : SourceProgram) (cells L w capacity : ℕ)
    (source target : Source.Configuration) (s : State) (n : ℕ) (out : Machine.Memory)
    (writes : Finset ℕ)
    (hi : StepInputs P cells L w capacity source s)
    (hn : n ≤ timeAllowance L)
    (tr : Trace w (program P) capacity writes (label P source.pc) s.mem n
      (label P target.pc) out)
    (hmemory : MemoryInvariant cells target.mem out)
    (hpc : out (ar sourcePC) = target.pc) (hpcBound : target.pc ≤ P.length)
    (hh : target.halted = false) (hsource : Source.step P source = PMF.pure target)
    (hfrontier : out (ar 112) ≤ s.mem (ar 112) + allocationAllowance L) :
    StepWitness P cells L w capacity source s := by
  apply Classical.choice
  have hactive : s.halted = false := hi.representation.halted.trans hi.active
  obtain ⟨t, hrun, htpc, hth, htm, httime, htpeak⟩ :=
    trace_run_pmf tr s hi.representation.physical_pc hactive rfl
  have hr : Represents P cells target t :=
    ⟨by rw [htm]; exact hmemory, by rw [htm]; exact hpc, hpcBound,
      htpc, hth.trans hh.symm⟩
  exact ⟨stepWitnessOfRun P cells L w capacity source target s t n hn hrun hr hsource
    (by rw [htm]; exact tr.bound hi.live) (by rw [htm]; exact hfrontier) httime htpeak⟩

def arithmeticStep (P : SourceProgram) (cells L w capacity : ℕ)
    (source : Source.Configuration) (s : State)
    (hi : StepInputs P cells L w capacity source s)
    (op : Signed.Operation) (destination left right : ℕ)
    (hiop : P[source.pc]? = some (arithmeticSource op destination left right)) :
    StepWitness P cells L w capacity source s := by
  apply Classical.choice
  have hb : destination < cells ∧ left < cells ∧ right < cells ∧
      Algorithm.bits (source.mem left) ≤ L ∧ Algorithm.bits (source.mem right) ≤ L := by
    have h := hi.bounds _ hiop
    cases op <;> exact h
  have hpclt : source.pc < P.length := (List.getElem?_eq_some_iff.mp hiop).1
  have hnpc : min P.length (source.pc + 1) = source.pc + 1 := Nat.min_eq_right (by omega)
  have hnext : source.pc + 1 < 2 ^ w := lt_of_le_of_lt (by omega) hi.source_pc
  have hc := instruction_at P source.pc _ hiop
  rw [arithmetic_instruction] at hc
  obtain ⟨n, out, hn, tr, hmemory, _, hfrontier, hpc⟩ :=
    arithmetic_trace op destination left right (source.pc + 1) cells L w capacity
      (label P source.pc) (label P (source.pc + 1)) source.mem s.mem (program P) hc
      hi.representation.memory hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
      hi.live hi.registers hi.table
      ((Nat.mul_le_mul_left 3 (Nat.add_le_add_left (arithmetic_allocation_allowance op L) _)).trans
        hi.arena) hi.words hnext
  let target : Source.Configuration :=
    ⟨source.pc + 1,
      source.mem.update destination (op.eval (source.mem left) (source.mem right)), false⟩
  have hs : Source.step P source = PMF.pure target := by
    cases op <;> simp only [Source.step, hi.active, Bool.false_eq_true, ↓reduceIte,
      arithmeticSource, hiop, FasterSVP.RAM.Instr.exec,
      Source.advance, hnpc, target, Signed.Operation.eval]
  exact ⟨stepWitnessOfTrace P cells L w capacity source target s n out _ hi
    (hn.trans (by have h := arithmetic_time_allowance op L; omega)) tr hmemory hpc
    (by dsimp [target]; omega) rfl hs
    (hfrontier.trans (Nat.add_le_add_left (arithmetic_allocation_allowance op L) _))⟩

def dataStep (P : SourceProgram) (cells L w capacity : ℕ)
    (source : Source.Configuration) (s : State)
    (hi : StepInputs P cells L w capacity source s)
    (op : DataOperation) (hiop : P[source.pc]? = some op.source) :
    StepWitness P cells L w capacity source s := by
  apply Classical.choice
  have hb : op.Ranges cells source.mem ∧ Algorithm.bits (op.operand source.mem) ≤ L := by
    have h := hi.bounds _ hiop
    cases op with
    | constant d z => exact ⟨h.1, h.2⟩
    | load d a => exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
    | store a v => exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
  have hpclt : source.pc < P.length := (List.getElem?_eq_some_iff.mp hiop).1
  have hnpc : min P.length (source.pc + 1) = source.pc + 1 := Nat.min_eq_right (by omega)
  have hnext : source.pc + 1 < 2 ^ w := lt_of_le_of_lt (by omega) hi.source_pc
  have hc := instruction_at P source.pc _ hiop
  rw [data_instruction] at hc
  have hiData : DataOperation.Inputs op cells w capacity source.mem s.mem :=
    ⟨hi.representation.memory, hb.1, hi.live, hi.registers, hi.table,
      (Nat.mul_le_mul_left 3 (Nat.add_le_add_left
        (data_instruction_allocation_allowance op source.mem L hb.2) _)).trans hi.arena,
      hi.words⟩
  obtain ⟨out, tr, hmemory, hfrontier, hpc⟩ := data_instruction_trace op (source.pc + 1)
    cells w capacity (label P source.pc) (label P (source.pc + 1)) source.mem s.mem
      (program P) hc hiData hnext
  let target : Source.Configuration := ⟨source.pc + 1, op.eval source.mem, false⟩
  have hs : Source.step P source = PMF.pure target := by
    cases op <;> simp [Source.step, hi.active, DataOperation.source, hiop,
      FasterSVP.RAM.Instr.exec, Source.advance, hnpc, target, DataOperation.eval]
  exact ⟨stepWitnessOfTrace P cells L w capacity source target s (1093 + op.work source.mem)
    out _ hi (data_instruction_time_allowance op source.mem L hb.2) tr hmemory hpc
    (by dsimp [target]; omega) rfl hs
    (by
      rw [hfrontier]
      exact Nat.add_le_add_left
        (data_instruction_allocation_allowance op source.mem L hb.2) _)⟩

theorem label_min (P : SourceProgram) (pc : ℕ) :
    label P (min P.length pc) = label P pc := by
  by_cases h : pc ≤ P.length
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), label_outOfRange P pc (by omega)]

def jumpStep (P : SourceProgram) (cells L w capacity : ℕ)
    (source : Source.Configuration) (s : State)
    (hi : StepInputs P cells L w capacity source s)
    (condition destination : ℕ) (hiop : P[source.pc]? = some (.jmpPos condition destination)) :
    StepWitness P cells L w capacity source s := by
  apply Classical.choice
  have hb : condition < cells := hi.bounds _ hiop
  have hpclt : source.pc < P.length := (List.getElem?_eq_some_iff.mp hiop).1
  have hnpc : min P.length (source.pc + 1) = source.pc + 1 := Nat.min_eq_right (by omega)
  have hnext : source.pc + 1 < 2 ^ w := lt_of_le_of_lt (by omega) hi.source_pc
  have htarget : min P.length destination < 2 ^ w :=
    (Nat.min_le_left _ _).trans_lt hi.source_pc
  have hc := instruction_at P source.pc _ hiop
  rw [jump_instruction] at hc
  obtain ⟨out, tr, hmemory, hfrontier, hpc⟩ := jump_instruction_trace condition
    (min P.length destination) (source.pc + 1) (label P destination)
      (label P (source.pc + 1)) cells w capacity (label P source.pc)
      (label P (source.pc + 1)) source.mem s.mem (program P) hc
      hi.representation.memory hb hi.live hi.registers hi.table hi.words htarget hnext
  let target : Source.Configuration :=
    ⟨if 0 < source.mem condition then min P.length destination else source.pc + 1,
      source.mem, false⟩
  have hs : Source.step P source = PMF.pure target := by
    by_cases hp : 0 < source.mem condition <;>
      simp [Source.step, hi.active, hiop, FasterSVP.RAM.Instr.exec, Source.advance,
        hp, hnpc, target]
  have htr : Trace w (program P) capacity jumpInstructionWrites (label P source.pc)
      s.mem (1091 + if 0 < source.mem condition then 11 else 12) (label P target.pc) out := by
    simpa only [target, apply_ite (label P), label_min] using tr
  exact ⟨stepWitnessOfTrace P cells L w capacity source target s _ out _ hi
    (jump_instruction_time_allowance source.mem condition L) htr hmemory hpc
    (by
      dsimp [target]
      split_ifs
      · exact Nat.min_le_left _ _
      · omega) rfl hs
    (by rw [hfrontier]; omega)⟩

def haltStep (P : SourceProgram) (cells L w capacity : ℕ)
    (source : Source.Configuration) (s : State)
    (hi : StepInputs P cells L w capacity source s)
    (hcode : (program P)[label P source.pc]? = some .halt)
    (hsource : Source.step P source = PMF.pure { source with halted := true }) :
    StepWitness P cells L w capacity source s := by
  let target : Source.Configuration := {source with halted := true}
  let t : State := s.advance w s.pc s.mem true
  have hactive : s.halted = false := hi.representation.halted.trans hi.active
  have hc : (program P)[s.pc]? = some .halt := by
    rw [hi.representation.physical_pc]
    exact hcode
  have hrun : run w (program P) 1 s = PMF.pure t := by
    simp [run, runO, stepO, hactive, hc, t]
  have hr : Represents P cells target t :=
    ⟨hi.representation.memory, hi.representation.native_pc,
      hi.representation.pc_bound, hi.representation.physical_pc, rfl⟩
  exact stepWitnessOfRun P cells L w capacity source target s t 1
    (by dsimp [timeAllowance]; omega) hrun hr hsource hi.live
    (by dsimp [t, State.advance]; omega)
    rfl (max_le_max_left _ (Nat.mul_le_mul_left w hi.live))

/-- The opcode split has no target-execution assumption: only source address,
operand-width and physical-capacity inputs are supplied. -/
def deterministicStep (P : SourceProgram) (cells L w capacity : ℕ)
    (source : Source.Configuration) (s : State)
    (hi : StepInputs P cells L w capacity source s)
    (hrand : ∀ d, P[source.pc]? ≠ some (.randBit d)) :
    StepWitness P cells L w capacity source s := by
  cases hiop : P[source.pc]? with
  | none =>
    have hpc : source.pc = P.length := by
      have h := List.getElem?_eq_none_iff.mp hiop
      have hbound := hi.representation.pc_bound
      omega
    exact haltStep P cells L w capacity source s hi
      (by rw [hpc]; exact program_halt P)
      (by simp [Source.step, hi.active, hiop])
  | some i =>
    cases i with
    | const d z => exact dataStep P cells L w capacity source s hi (.constant d z) hiop
    | add d a b => exact arithmeticStep P cells L w capacity source s hi .add d a b hiop
    | sub d a b => exact arithmeticStep P cells L w capacity source s hi .sub d a b hiop
    | mul d a b => exact arithmeticStep P cells L w capacity source s hi .mul d a b hiop
    | ediv d a b => exact arithmeticStep P cells L w capacity source s hi .ediv d a b hiop
    | emod d a b => exact arithmeticStep P cells L w capacity source s hi .emod d a b hiop
    | load d a => exact dataStep P cells L w capacity source s hi (.load d a) hiop
    | store a v => exact dataStep P cells L w capacity source s hi (.store a v) hiop
    | jmpPos a t => exact jumpStep P cells L w capacity source s hi a t hiop
    | randBit d => exact False.elim (hrand d hiop)
    | halt =>
      have hc := instruction_at P source.pc .halt hiop
      have hhalt := hc 0 (by change 0 < 1; omega)
      have hcode : (program P)[label P source.pc]? = some .halt := by
        simpa only [Nat.add_zero, instruction, haltBody, Body.atom, List.getElem?_cons_zero]
          using hhalt
      exact haltStep P cells L w capacity source s hi hcode
        (by simp [Source.step, hi.active, hiop])

end LinftySVP.WordRAM.Compiler
