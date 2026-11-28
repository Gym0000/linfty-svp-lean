import LinftySVP.WordRAM.Source
import LinftySVP.WordRAM.Resources

/-! # The public source-to-Word-RAM transfer theorem

Clients state termination in the source machine. They do not have to establish
termination of the target stopping kernel separately. A backend certificate
contains the fixed target program, exact local transition law, physical costs
and representation of halting. The same certificate transports every output
observation and every success event of the original integer RAM.
-/

noncomputable section

namespace LinftySVP.WordRAM

namespace Backend

variable {α : Type*} {step : α → PMF α}

theorem halted_of_source (b : Backend α step) (halted : α → Bool)
    (reflects : ∀ t, b.boundary t → t.halted = halted (b.decode t))
    (n : ℕ) (s : W.State) (hs : b.boundary s)
    (hh : ∀ a ∈ (sourceRun step n (b.decode s)).support, halted a = true) :
    ∀ z ∈ (b.segments n s).support, z.2.halted = true := by
  intro z hz
  rw [reflects z.2 (b.segments_boundary n s hs z hz)]
  apply hh
  rw [← b.segments_law n s hs]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩

end Backend

/-- One certificate for an assembled source program. The `Backend` fields are
obligations about its actual target instruction list; no compiler existence,
free encoder or target execution oracle is postulated by this structure. -/
structure IntegerBackend (P : Algorithm.Program) where
  backend : Backend Source.Configuration (Source.step P)
  halted : ∀ s, backend.boundary s → s.halted = (backend.decode s).halted

namespace IntegerBackend

theorem source_halted (b : IntegerBackend P) (n : ℕ) (s : W.State)
    (initial : Algorithm.State) (hs : b.backend.boundary s)
    (hi : b.backend.decode s = Source.normalize P initial)
    (hh : ∀ t ∈ (Algorithm.run P n initial).support, t.halted = true) :
    ∀ z ∈ (b.backend.segments n s).support, z.2.halted = true := by
  apply b.backend.halted_of_source Source.Configuration.halted b.halted n s hs
  intro a ha
  change a ∈ (Source.run P n (b.backend.decode s)).support at ha
  rw [hi, ← Source.run_law] at ha
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  exact hh t ht

/-- Exact equality with the original integer-RAM output law, rather than
only equality with an auxiliary transition system. Source termination is
the sole termination premise. -/
theorem output_law (b : IntegerBackend P) (n : ℕ) (s : W.State)
    (initial : Algorithm.State) (hs : b.backend.boundary s)
    (hi : b.backend.decode s = Source.normalize P initial)
    (hh : ∀ t ∈ (Algorithm.run P n initial).support, t.halted = true)
    {β : Type*} (observe : Bool → Algorithm.Memory → β) :
    (W.run b.backend.wordSize b.backend.program (n * b.backend.maxSteps) s).map
        (fun t => observe (b.backend.decode t).halted (b.backend.decode t).mem) =
      (Algorithm.run P n initial).map (fun t => observe t.halted t.mem) := by
  have h := b.backend.observed_law (fun t => observe t.halted t.mem) n s hs
    (b.source_halted n s initial hs hi hh)
  rw [hi] at h
  simp only [Function.comp_def] at h
  exact h.trans (Source.observed_law P n initial observe).symm

end IntegerBackend
end LinftySVP.WordRAM
