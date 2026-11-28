import LinftySVP.WordRAM.ABIOutput

/-! # Located output serialization in an arbitrary random caller

Only instructions in the reached output epilogue are proved deterministic.
The ambient program may contain arbitrary random or oracle instructions away
from the serializer.  The descriptor read and staging phase use their ordinary
trace theorem, and the protected copying phase retains its frozen resource
proof.
-/

noncomputable section

namespace LinftySVP.WordRAM.ABIOutputLocated

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def code (base : ℕ) : Program :=
  ABIOutput.serialBody.code base (base + ABIOutput.serialBody.size) ++
    outputEpilogue (base + ABIOutput.serialBody.size)

theorem code_length (base : ℕ) : (code base).length = ABIOutput.serialBody.size + 36 := by
  simp [code, ABIOutput.serialBody.sized, outputEpilogue_length]

theorem prefix_at (base : ℕ) (C : Program) (hc : CallCodeAt C base (code base)) :
    CallCodeAt C base (ABIOutput.serialBody.code base (base + ABIOutput.serialBody.size)) := by
  intro j hj
  have h := hc j (by simp only [code, List.length_append]; omega)
  simpa only [code, List.getElem?_append_left hj] using h

theorem epilogue_at (base : ℕ) (C : Program) (hc : CallCodeAt C base (code base)) :
    EpilogueCodeAt C (base + ABIOutput.serialBody.size) := by
  intro j hj
  have h := hc (ABIOutput.serialBody.size + j) (by
    simp only [code_length]
    omega)
  have hlen := ABIOutput.serialBody.sized base (base + ABIOutput.serialBody.size)
  change C[base + (ABIOutput.serialBody.size + j)]? =
    (ABIOutput.serialBody.code base (base + ABIOutput.serialBody.size) ++
      outputEpilogue (base + ABIOutput.serialBody.size))[ABIOutput.serialBody.size + j]? at h
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left] at h
  simpa only [Nat.add_assoc] using h

theorem code_plain (base : ℕ) : (code base).Deterministic ∧ (code base).OracleFree := by
  constructor
  · intro i hi d
    rcases List.mem_append.mp hi with hi | hi
    · exact ABIOutput.prefix_deterministic _ _ i hi d
    · exact (outputEpilogue_plain _).1 i hi d
  · intro i hi d
    rcases List.mem_append.mp hi with hi | hi
    · exact ABIOutput.serialBody.oracleFree _ _ i hi d
    · exact (outputEpilogue_plain _).2 i hi d

private def EpilogueLive (base : ℕ) (s : State) : Prop :=
  s.halted = true ∨ base ≤ s.pc ∧ s.pc < base + 36

private theorem epilogue_step (w base : ℕ) (C : Program)
    (hc : EpilogueCodeAt C base) (s : State) (hs : EpilogueLive base s) :
    step w C s = PMF.pure (stepFn w noOracle C s) ∧
      EpilogueLive base (stepFn w noOracle C s) ∧
      (stepFn w noOracle C s).time ≤ s.time + 1 := by
  by_cases hh : s.halted = true
  · simp [step, stepO, stepFn, hh, EpilogueLive]
  have hfalse : s.halted = false := by simpa using hh
  have hr : base ≤ s.pc ∧ s.pc < base + 36 := hs.resolve_left hh
  let j := s.pc - base
  have hj : j < 36 := by dsimp [j]; omega
  have hp : s.pc = base + j := by dsimp [j]; omega
  have hcode := hc j hj
  interval_cases j <;>
    norm_num [outputEpilogue, outputPack, outputDecode] at hcode
  all_goals
    simp [step, stepO, stepFn, hfalse, hp, hcode, Instr.exec, State.advance, EpilogueLive]
  all_goals first | omega | (split_ifs <;> omega)

private theorem epilogue_iterate (w base : ℕ) (C : Program)
    (hc : EpilogueCodeAt C base) (n : ℕ) (s : State) (hs : EpilogueLive base s) :
    run w C n s = PMF.pure ((stepFn w noOracle C)^[n] s) ∧
      EpilogueLive base ((stepFn w noOracle C)^[n] s) ∧
      ((stepFn w noOracle C)^[n] s).time ≤ s.time + n := by
  induction n generalizing s with
  | zero => exact ⟨rfl, hs, by simp⟩
  | succ n ih =>
    obtain ⟨hlaw, hlive, htime⟩ := epilogue_step w base C hc s hs
    obtain ⟨hrest, hfinal, htime'⟩ := ih (stepFn w noOracle C s) hlive
    refine ⟨?_, ?_, ?_⟩
    · change (step w C s).bind (run w C n) = _
      rw [hlaw, PMF.pure_bind, hrest, Function.iterate_succ_apply]
    · simpa only [Function.iterate_succ_apply] using hfinal
    · rw [Function.iterate_succ_apply]
      omega

/-- The frozen protected epilogue has a pure actual run in any ambient
program.  Its control stays within its own 36 instructions, so randomness
elsewhere in the program is irrelevant. -/
theorem epilogue_run (w base : ℕ) (C : Program) (hc : EpilogueCodeAt C base)
    (s : State) (m : Machine.Memory) (B K : ℕ) (hw : 5 ≤ w)
    (hp : s.pc = base) (hh : s.halted = false) (hm : LaneRel 0 m s.mem)
    (hword : m 0 < 2 ^ w) (hB : 6 ≤ B) (hlive : usedCells s.mem ≤ B)
    (hpeak : s.peak ≤ K) (hK : w * B ≤ K) :
    ∃ t, run w C (32 + 6 * m 0) s = PMF.pure t ∧ t.halted = true ∧
      readOutput t.mem = readOutput m ∧ t.time ≤ s.time + (32 + 6 * m 0) ∧
      t.peak ≤ K := by
  let f := stepFn w noOracle C
  let F := 32 + 6 * m 0
  obtain ⟨n, hn, hhalt, houtput, hresource⟩ :=
    outputEpilogue_run w base hw C hc s m B K hp hh hm hword hB hlive hpeak hK
  obtain ⟨hlaw, _, htime⟩ := epilogue_iterate w base C hc F s (Or.inr ⟨by omega, by omega⟩)
  have hfinal : f^[F] s = f^[n] s := by
    calc
      f^[F] s = f^[F - n] (f^[n] s) := by
        rw [← Function.iterate_add_apply]
        congr 1
        dsimp [F]
        omega
      _ = f^[n] s := iterate_halted w noOracle C _ _ hhalt
  refine ⟨f^[F] s, hlaw, ?_, ?_, htime, ?_⟩
  · rw [hfinal]
    exact hhalt
  · rw [hfinal]
    exact houtput
  · rw [hfinal]
    exact hresource

/-- Complete located serializer execution.  This is a pure law for the
reached serializer only; the surrounding program may be randomized. -/
theorem run_law (source : Algorithm.Memory) (cells w capacity base : ℕ)
    (C : Program) (hc : CallCodeAt C base (code base)) (s : State)
    (hi : ABIOutput.Inputs source cells w capacity s.mem)
    (hp : s.pc = base) (hh : s.halted = false) :
    ∃ t, run w C (ABIOutput.work source) s = PMF.pure t ∧ t.halted = true ∧
      readOutput t.mem = Algorithm.readBits source ∧
      t.time ≤ s.time + ABIOutput.work source ∧
      t.peak ≤ max s.peak (w * capacity) := by
  let n := 13 * (source 0).toNat.bits.length + 20 + 7 * (source 0).toNat
  let F := 32 + 6 * (source 0).toNat
  obtain ⟨out, tr, hout, hhead⟩ := ABIOutput.prefix_trace source cells w capacity base
    (base + ABIOutput.serialBody.size) C (prefix_at base C hc) s.mem hi
  obtain ⟨u, hlaw, hupc, huh, humem, hutime, hupeak⟩ :=
    trace_run_pmf tr s hp hh rfl
  have hlength : (source 0).toNat < 2 ^ w := by
    have hl := hi.length
    have hc := hi.table
    have hw := hi.words
    dsimp [Compiler.tableBase] at hc
    omega
  have hcap : 6 ≤ capacity := by
    have hc := hi.registers
    dsimp [ar, laneAddr] at hc
    omega
  have hum : usedCells u.mem ≤ capacity := by rw [humem]; exact tr.bound hi.live
  obtain ⟨t, htail, hhalt, houtput, htime, hpeak⟩ := epilogue_run w
    (base + ABIOutput.serialBody.size) C (epilogue_at base C hc) u
    (ABIOutput.laneZero u.mem) capacity (max s.peak (w * capacity)) hi.five hupc huh
    (ABIOutput.laneZero_rel _) (by rw [humem, hhead]; exact hlength) hcap hum hupeak
    (le_max_right _ _)
  have hheader : (ABIOutput.laneZero u.mem) 0 = (source 0).toNat := by
    rw [humem]
    exact hhead
  rw [hheader] at htail htime
  have hfuel : ABIOutput.work source = n + F := by dsimp [ABIOutput.work, n, F]; omega
  refine ⟨t, ?_, hhalt, houtput.trans (by rw [humem]; exact hout), ?_, hpeak⟩
  · rw [hfuel]
    change runO w noOracle C (n + F) s = _
    rw [runO_add]
    change (run w C n s).bind (run w C F) = _
    rw [hlaw, PMF.pure_bind]
    exact htail
  · change u.time = s.time + n at hutime
    rw [hfuel]
    dsimp [F] at htime ⊢
    omega

/-- Padding after the real halt does not charge or execute another phase.
This form permits one common serializer fuel bound on all random branches. -/
theorem run_law_of_le (source : Algorithm.Memory) (cells w capacity base fuel : ℕ)
    (C : Program) (hc : CallCodeAt C base (code base)) (s : State)
    (hi : ABIOutput.Inputs source cells w capacity s.mem)
    (hp : s.pc = base) (hh : s.halted = false) (hf : ABIOutput.work source ≤ fuel) :
    ∃ t, run w C fuel s = PMF.pure t ∧ t.halted = true ∧
      readOutput t.mem = Algorithm.readBits source ∧
      t.time ≤ s.time + ABIOutput.work source ∧
      t.peak ≤ max s.peak (w * capacity) := by
  obtain ⟨t, ht, hhalt, ho, htime, hpeak⟩ := run_law source cells w capacity base C hc s hi hp hh
  refine ⟨t, ?_, hhalt, ho, htime, hpeak⟩
  rw [show fuel = ABIOutput.work source + (fuel - ABIOutput.work source) by omega]
  change runO w noOracle C (ABIOutput.work source + _) s = _
  rw [runO_add]
  change (run w C (ABIOutput.work source) s).bind _ = _
  rw [ht, PMF.pure_bind]
  exact runO_halted w noOracle C _ t hhalt

theorem spec_of_le (source : Algorithm.Memory) (cells w capacity base fuel : ℕ)
    (C : Program) (hc : CallCodeAt C base (code base)) (s : State)
    (hi : ABIOutput.Inputs source cells w capacity s.mem)
    (hp : s.pc = base) (hh : s.halted = false) (hf : ABIOutput.work source ≤ fuel)
    (t : State) (ht : t ∈ (run w C fuel s).support) :
    t.halted = true ∧ readOutput t.mem = Algorithm.readBits source ∧
      t.time ≤ s.time + ABIOutput.work source ∧
      t.peak ≤ max s.peak (w * capacity) := by
  obtain ⟨u, hu, hhalt, ho, htime, hpeak⟩ :=
    run_law_of_le source cells w capacity base fuel C hc s hi hp hh hf
  rw [hu] at ht
  have he := (PMF.mem_support_pure_iff u t).mp ht
  subst t
  exact ⟨hhalt, ho, htime, hpeak⟩

end LinftySVP.WordRAM.ABIOutputLocated
