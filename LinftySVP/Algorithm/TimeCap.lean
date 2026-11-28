import LinftySVP.Algorithm.SpaceFromTime
import LinftySVP.Algorithm.Specification
import FastersvpLean.GDD26.A4MathCompletion

/-!
# Certified observation fuel from actual charged time

Every public RAM step whose result is still running pays at least one unit.
An out-of-code halt can cost zero, so a relative charged-time bound `T` gives
the observation fuel `T + 1`. The complete state law is unchanged; neither
randomness nor only the output projection is being approximated.

The normalized certificates below reuse their original program, correctness,
and actual resource bounds. An observation bound is semantic metadata, not a
machine instruction: computing and storing a private interpreter's runtime cap
is still a separate, charged implementation obligation.
-/

noncomputable section

namespace LinftySVP.Algorithm

private theorem instructionCost_pos (m : Memory) (i : Instr) :
    1 ≤ instructionCost m i := by
  cases i <;> simp only [instructionCost, FasterSVP.RAM.Instr.cost] <;> omega

/-- A step ending in a running state started in a running state and paid at
least one charged time unit. Zero-cost out-of-code halting is excluded by its
actual result, rather than by a code-coverage assumption. -/
theorem step_running_time (P : Program) (s t : State)
    (ht : t ∈ (step P s).support) (hr : t.halted = false) :
    s.halted = false ∧ s.time + 1 ≤ t.time := by
  unfold step FasterSVP.RAM.step at ht
  split at ht
  · rename_i hs
    have heq := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    simp_all
  · rename_i hs
    refine ⟨(by simpa using hs), ?_⟩
    split at ht
    · have heq := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      simp at hr
    · have heq := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      simp [FasterSVP.RAM.State.advance] at hr
    · obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      simp only [FasterSVP.RAM.State.advance, FasterSVP.RAM.Instr.cost]
      omega
    · rename_i i _ _ _
      have heq := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      have hc := instructionCost_pos s.mem i
      change s.time + 1 ≤ s.time + instructionCost s.mem i
      omega

/-- A still-running path has paid at least its number of actual small steps.
This works for arbitrary starting pc, memory, and accumulated resource data. -/
theorem run_running_time (P : Program) (fuel : ℕ) (s t : State)
    (ht : t ∈ (run P fuel s).support) (hr : t.halted = false) :
    s.halted = false ∧ s.time + fuel ≤ t.time := by
  induction fuel generalizing s t with
  | zero =>
    have heq := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    exact ⟨hr, by omega⟩
  | succ fuel ih =>
    obtain ⟨u, hu, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨huRun, huTime⟩ := ih u t ht hr
    obtain ⟨hsRun, hsTime⟩ := step_running_time P s u hu huRun
    exact ⟨hsRun, by omega⟩

/-- Any supported run prefix extends to a supported path of a chosen total
fuel. No positive lower bound on path probability is required. -/
theorem run_support_extend (P : Program) {prefixFuel total : ℕ} (s u : State)
    (hle : prefixFuel ≤ total) (hu : u ∈ (run P prefixFuel s).support) :
    ∃ t ∈ (run P total s).support,
      t ∈ (run P (total - prefixFuel) u).support := by
  obtain ⟨t, ht⟩ := (run P (total - prefixFuel) u).support_nonempty
  refine ⟨t, ?_, ht⟩
  have htotal : total = prefixFuel + (total - prefixFuel) := by omega
  rw [htotal, run_add]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨u, hu, ht⟩

/-- A certified halting distribution with relative elapsed time `T` has
already halted by observation fuel `T + 1`, even when the old observation
fuel was larger and even when its last step was an out-of-code halt. -/
theorem run_timeCap_halted (P : Program) (s : State) (fuel T : ℕ)
    (h : ∀ t ∈ (run P fuel s).support,
      t.halted = true ∧ t.time ≤ s.time + T) :
    ∀ t ∈ (run P (T + 1) s).support, t.halted = true := by
  by_cases hf : fuel ≤ T + 1
  · have heq := run_fuel_independent P s hf (fun t ht => (h t ht).1)
    intro t ht
    rw [heq] at ht
    exact (h t ht).1
  · intro u hu
    by_contra hr
    have huTime := (run_running_time P (T + 1) s u hu (by simpa using hr)).2
    obtain ⟨t, ht, htail⟩ := run_support_extend P (total := fuel) s u (by omega) hu
    have hmono := (run_resources_mono P (fuel - (T + 1)) u t htail).1
    have htime := (h t ht).2
    omega

/-- The complete state distribution at any certified halting fuel is equal
to its distribution at the actual relative time envelope plus one. This is
an exact law, including all random paths and original resource counters. -/
theorem run_timeCap_eq (P : Program) (s : State) (fuel T : ℕ)
    (h : ∀ t ∈ (run P fuel s).support,
      t.halted = true ∧ t.time ≤ s.time + T) :
    run P (T + 1) s = run P fuel s := by
  by_cases hf : fuel ≤ T + 1
  · exact run_fuel_independent P s hf (fun t ht => (h t ht).1)
  · exact (run_fuel_independent P s (show T + 1 ≤ fuel by omega)
      (run_timeCap_halted P s fuel T h)).symm

namespace SubroutineCertificate

end SubroutineCertificate

end LinftySVP.Algorithm

namespace LinftySVP.Literature

open Algorithm

namespace PolynomialSubroutine

end PolynomialSubroutine

end LinftySVP.Literature
