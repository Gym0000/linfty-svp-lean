import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Algorithm.SpaceFromTime

/-!
# A common time-only contract for returning procedures

`Proc` is the small public facade over the structured compiler. It keeps fixed
closed code, its exact stopping distribution, a relational postcondition, and
actual instruction/time bounds. All time bounds use one abstract enclosing code
capacity, so consumers never handle compiler-generated program counters.

There is deliberately no independent peak-space field. The standalone
`runSpec` derives sparse-RAM peak space from actual execution time. The older
`Procedure` and `PlacedProcedure` certificates embed without changing code or
probabilities, while their finer peak bounds remain available in their original
interfaces.
-/

noncomputable section

namespace LinftySVP.Algorithm.Structured

namespace Returning

end Returning

namespace Proc

private theorem step_live_peak_time (P : Program) (s t : State)
    (base offset previousPeak : ℕ)
    (hmem : space s.mem + offset ≤ base + 2 * s.time)
    (hpeak : s.peak + offset ≤ max (previousPeak + offset) (base + 2 * s.time))
    (ht : t ∈ (step P s).support) :
    space t.mem + offset ≤ base + 2 * t.time ∧
      t.peak + offset ≤ max (previousPeak + offset) (base + 2 * t.time) := by
  unfold step FasterSVP.RAM.step at ht
  split at ht
  · have heq := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    exact ⟨hmem, hpeak⟩
  · split at ht
    · have heq := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      exact ⟨hmem, hpeak⟩
    · have heq := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      change space s.mem + offset ≤ base + 2 * (s.time + 1) ∧
        max s.peak (space s.mem) + offset ≤
          max (previousPeak + offset) (base + 2 * (s.time + 1))
      omega
    · rename_i d hlookup
      obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      have h := space_update_le s.mem d (if b then (1 : ℤ) else 0)
      have hb : bits (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> decide
      dsimp only [FasterSVP.RAM.State.advance, FasterSVP.RAM.Instr.cost,
        addressBits, bits, space] at *
      omega
    · rename_i i hhalt hrand hlookup
      have heq := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      have h := exec_space_growth i s.mem s.pc
      change space (i.exec s.pc s.mem).2 + offset ≤
          base + 2 * (s.time + instructionCost s.mem i) ∧
        max s.peak (space (i.exec s.pc s.mem).2) + offset ≤
          max (previousPeak + offset) (base + 2 * (s.time + instructionCost s.mem i))
      omega

private theorem run_live_peak_time (P : Program) (fuel : ℕ) (s t : State)
    (base offset previousPeak : ℕ)
    (hmem : space s.mem + offset ≤ base + 2 * s.time)
    (hpeak : s.peak + offset ≤ max (previousPeak + offset) (base + 2 * s.time))
    (ht : t ∈ (Algorithm.run P fuel s).support) :
    space t.mem + offset ≤ base + 2 * t.time ∧
      t.peak + offset ≤ max (previousPeak + offset) (base + 2 * t.time) := by
  induction fuel generalizing s t with
  | zero =>
    have heq := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    exact ⟨hmem, hpeak⟩
  | succ fuel ih =>
    obtain ⟨u, hu, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨hmu, hpu⟩ := step_live_peak_time P s u base offset previousPeak hmem hpeak hu
    exact ih u t hmu hpu ht

/-- The complete previous peak is retained by maximum, while only initial
live memory grows with new time. This supports arbitrary caller counters,
including a large peak recorded before the call began. -/
theorem run_peak_le_max_initial (P : Program) (fuel : ℕ) (s t : State)
    (ht : t ∈ (Algorithm.run P fuel s).support) :
    t.peak ≤ max s.peak (space s.mem + 2 * (t.time - s.time)) := by
  have h := (run_live_peak_time P fuel s t (space s.mem) (2 * s.time) s.peak
    le_rfl (le_max_left _ _) ht).2
  omega

end Proc
end LinftySVP.Algorithm.Structured
