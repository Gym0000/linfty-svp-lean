import LinftySVP.WordRAM.CompilerControl

/-! # Actual microstep prefixes of the compiled core

Every active prefix fetches an instruction. The reserved constant used to
replace a halt is recovered from the same terminal execution's invariant.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler.Control

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary.Machine

theorem exec_pc_bound (C : Program) (w pc : ℕ) (m : Memory) (i : Instr)
    (hc : C[pc]? = some i) (hlast : C[C.length - 1]? = some .halt)
    (htargets : ∀ j ∈ C, Target C.length j) (hi : i ≠ .halt) :
    (i.exec w pc m).1 < C.length := by
  have hp := (List.getElem?_eq_some_iff.mp hc).1
  have hn : pc + 1 < C.length := by
    by_contra hn
    have he : pc = C.length - 1 := by omega
    rw [he, hlast] at hc
    exact hi (Option.some.inj hc).symm
  have ht := htargets i (List.mem_of_getElem? hc)
  cases i <;> simp only [Instr.exec]
  all_goals first | exact hn | exact hp | (split_ifs <;> assumption)

private theorem ordinary_transition (w : ℕ) (C : Program) (s : State) (i : Instr)
    (hh : s.halted = false) (hc : C[s.pc]? = some i) (hi : Ordinary i) :
    step w C s = PMF.pure (s.advance w (i.exec w s.pc s.mem).1 (i.exec w s.pc s.mem).2 false) := by
  cases i <;> simp_all [step, stepO, Ordinary]

theorem step_pc_bound (C : Program) (w : ℕ) (s t : State)
    (ho : C.OracleFree) (hlast : C[C.length - 1]? = some .halt)
    (htargets : ∀ j ∈ C, Target C.length j)
    (hp : s.pc < C.length) (ht : t ∈ (step w C s).support) (ha : t.halted = false) :
    t.pc < C.length := by
  cases hh : s.halted with
  | true =>
    simp only [step, stepO, hh, ↓reduceIte] at ht
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
    exact hp
  | false =>
    obtain ⟨i, hc⟩ : ∃ i, C[s.pc]? = some i :=
      ⟨C[s.pc], List.getElem?_eq_some_iff.mpr ⟨hp, rfl⟩⟩
    by_cases hhalt : i = .halt
    · subst i
      simp only [step, stepO, hh, Bool.false_eq_true, ↓reduceIte, hc] at ht
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
      simp [State.advance] at ha
    · by_cases hrand : ∃ d, i = .randBit d
      · obtain ⟨d, rfl⟩ := hrand
        simp only [step, stepO, hh, Bool.false_eq_true, ↓reduceIte, hc] at ht
        obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
        exact exec_pc_bound C w s.pc s.mem (.randBit d) hc hlast htargets (by simp)
      · have hord : Ordinary i := by
          have hno := ho i (List.mem_of_getElem? hc)
          cases i <;> simp_all [Ordinary]
        rw [ordinary_transition w C s i hh hc hord] at ht
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
        exact exec_pc_bound C w s.pc s.mem i hc hlast htargets hhalt

theorem run_pc_bound (C : Program) (w fuel : ℕ) (s t : State)
    (ho : C.OracleFree) (hlast : C[C.length - 1]? = some .halt)
    (htargets : ∀ j ∈ C, Target C.length j)
    (hp : s.pc < C.length) (ht : t ∈ (run w C fuel s).support) (ha : t.halted = false) :
    t.pc < C.length := by
  induction fuel generalizing s with
  | zero => obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht; exact hp
  | succ fuel ih =>
    obtain ⟨u, hu, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    by_cases hh : u.halted = true
    · rw [runO_halted w noOracle C fuel u hh] at ht
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
      simp [hh] at ha
    · exact ih u (step_pc_bound C w s u ho hlast htargets hp hu (by simpa using hh)) ht

theorem terminal_one_prefix (C : Program) (w K : ℕ) (s : State)
    (hone : ∀ t ∈ (run w C K s).support, t.mem oneReg = 1)
    (k : ℕ) (hk : k < K) (u : State) (hu : u ∈ (run w C k s).support)
    (ha : u.halted = false) (hc : C[u.pc]? = some .halt) : u.mem oneReg = 1 := by
  let t := u.advance w u.pc u.mem true
  have hrun : run w C (K - k) u = PMF.pure t := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K - k ≠ 0)
    rw [hn]
    change (step w C u).bind (run w C n) = _
    have hs : step w C u = PMF.pure t := by simp [step, stepO, ha, hc, t]
    rw [hs, PMF.pure_bind]
    exact runO_halted w noOracle C n t rfl
  have ht : t ∈ (run w C K s).support := by
    have he : K = k + (K - k) := by omega
    rw [he]
    change t ∈ (runO w noOracle C (k + (K - k)) s).support
    rw [runO_add]
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨u, hu, ?_⟩
    change t ∈ (run w C (K - k) u).support
    rw [hrun]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  exact hone t ht

theorem prefixSafe (P : SourceProgram) (w K : ℕ) (s : State)
    (hp : s.pc < (program P).length)
    (hone : ∀ t ∈ (run w (program P) K s).support, t.mem oneReg = 1) :
    Link.PrefixSafe w (program P) K s := by
  have hl : (program P)[(program P).length - 1]? = some .halt := by
    rw [program_length, Nat.add_sub_cancel]
    exact program_halt P
  intro k hk u hu ha
  exact ⟨run_pc_bound _ w k s u (program_oracleFree P) hl (program_targets P) hp hu ha,
    terminal_one_prefix _ w K s hone k hk u hu ha⟩

end LinftySVP.WordRAM.Compiler.Control
