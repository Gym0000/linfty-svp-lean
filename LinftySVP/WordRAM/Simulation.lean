import LinftySVP.Algorithm.Specification
import LinftySVP.Preprocessing.RoundingArithmetic
import FastersvpLean.GDD26.WordRAMLemmas

/-!
# Exact variable-length Word-RAM simulation

One source transition can execute a random, variable number of instructions.
The same stopping kernel carries the probability law, instruction count and
actual physical peak. The continuation identity is an obligation about the
fixed target instruction list, not a new macro instruction or oracle.

This layer never raises a source execution length to a polynomial power.
Polynomial overhead belongs to the bound of ONE segment.
-/

noncomputable section

namespace LinftySVP.WordRAM

namespace W
abbrev Program := FasterSVP.GDD26.WordRAM.Program
abbrev State := FasterSVP.GDD26.WordRAM.State
abbrev run := FasterSVP.GDD26.WordRAM.run
end W

private theorem bind_congr_on_support {α β : Type*} (p : PMF α)
    (f g : α → PMF β) (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp [hz]

/-- Fixed target text and a real stopping kernel at its represented boundaries.
`capacity` counts the complete physical address interval, including scratch,
input, output and retained caller data. It is not sparse support cardinality.
`maxSteps` is a per-source-step allowance. -/
structure Backend (α : Type*) (sourceStep : α → PMF α) where
  wordSize : ℕ
  program : W.Program
  oracleFree : FasterSVP.GDD26.WordRAM.Program.OracleFree program
  decode : W.State → α
  boundary : W.State → Prop
  capacity : ℕ
  maxSteps : ℕ
  segment : W.State → PMF (ℕ × W.State)
  segment_steps : ∀ s, boundary s → ∀ z ∈ (segment s).support, z.1 ≤ maxSteps
  segment_boundary : ∀ s, boundary s → ∀ z ∈ (segment s).support, boundary z.2
  segment_law : ∀ s, boundary s →
    (segment s).map (fun z => decode z.2) = sourceStep (decode s)
  segment_time : ∀ s, boundary s → ∀ z ∈ (segment s).support,
    z.2.time = s.time + z.1
  segment_peak : ∀ s, boundary s → ∀ z ∈ (segment s).support,
    z.2.peak ≤ max s.peak (wordSize * capacity)
  segment_correct : ∀ s, boundary s → ∀ fuel, maxSteps ≤ fuel →
    W.run wordSize program fuel s =
      (segment s).bind (fun z => W.run wordSize program (fuel - z.1) z.2)

namespace Backend

variable {α : Type*} {sourceStep : α → PMF α}

/-- A source step counter is proof metadata. All target steps are the existing
Word-RAM's charged instructions, and the executable target program is fixed. -/
def segments (b : Backend α sourceStep) : ℕ → W.State → PMF (ℕ × W.State)
  | 0, s => PMF.pure (0, s)
  | n + 1, s => (b.segment s).bind fun x =>
      (b.segments n x.2).map fun y => (x.1 + y.1, y.2)

def sourceRun (step : α → PMF α) : ℕ → α → PMF α
  | 0, a => PMF.pure a
  | n + 1, a => (step a).bind (sourceRun step n)

theorem segments_boundary (b : Backend α sourceStep) (n : ℕ) (s : W.State)
    (hs : b.boundary s) (z : ℕ × W.State) (hz : z ∈ (b.segments n s).support) :
    b.boundary z.2 := by
  induction n generalizing s z with
  | zero =>
    have he := (PMF.mem_support_pure_iff _ _).mp hz
    subst z
    exact hs
  | succ n ih =>
    obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ih x.2 (b.segment_boundary s hs x hx) y hy

theorem segments_steps (b : Backend α sourceStep) (n : ℕ) (s : W.State)
    (hs : b.boundary s) (z : ℕ × W.State) (hz : z ∈ (b.segments n s).support) :
    z.1 ≤ n * b.maxSteps := by
  induction n generalizing s z with
  | zero =>
    have he := (PMF.mem_support_pure_iff _ _).mp hz
    subst z
    simp
  | succ n ih =>
    obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have ha := b.segment_steps s hs x hx
    have hb := ih x.2 (b.segment_boundary s hs x hx) y hy
    dsimp only
    rw [Nat.succ_mul]
    omega

theorem segments_resources (b : Backend α sourceStep) (n : ℕ) (s : W.State)
    (hs : b.boundary s) (z : ℕ × W.State) (hz : z ∈ (b.segments n s).support) :
    z.2.time = s.time + z.1 ∧ z.2.peak ≤ max s.peak (b.wordSize * b.capacity) := by
  induction n generalizing s z with
  | zero =>
    have he := (PMF.mem_support_pure_iff _ _).mp hz
    subst z
    exact ⟨by simp, le_max_left _ _⟩
  | succ n ih =>
    obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨ht, hp⟩ := ih x.2 (b.segment_boundary s hs x hx) y hy
    have ha := b.segment_time s hs x hx
    have hb := b.segment_peak s hs x hx
    constructor
    · dsimp only
      omega
    · exact hp.trans (max_le hb (le_max_right _ _))

/-- Equality of probability measures, including adaptive source transitions.
No independence or fixed physical runtime is assumed. -/
theorem segments_law (b : Backend α sourceStep) (n : ℕ) (s : W.State)
    (hs : b.boundary s) :
    (b.segments n s).map (fun z => b.decode z.2) = sourceRun sourceStep n (b.decode s) := by
  induction n generalizing s with
  | zero => simp [segments, sourceRun, PMF.pure_map]
  | succ n ih =>
    simp only [segments, sourceRun, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    calc
      _ = (b.segment s).bind (fun x => sourceRun sourceStep n (b.decode x.2)) := by
        apply bind_congr_on_support
        intro x hx
        exact ih x.2 (b.segment_boundary s hs x hx)
      _ = _ := by
        rw [← b.segment_law s hs]
        simp only [PMF.bind_map, Function.comp_def]

/-- A full continuation theorem for N source transitions. Different outcomes
may use different physical instruction counts. -/
theorem segments_correct (b : Backend α sourceStep) (n : ℕ) (s : W.State)
    (hs : b.boundary s) (fuel : ℕ) (hf : n * b.maxSteps ≤ fuel) :
    W.run b.wordSize b.program fuel s =
      (b.segments n s).bind (fun z => W.run b.wordSize b.program (fuel - z.1) z.2) := by
  induction n generalizing s fuel with
  | zero => simp [segments]
  | succ n ih =>
    rw [b.segment_correct s hs fuel (by (rw [Nat.succ_mul] at hf; omega))]
    simp only [segments, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    apply bind_congr_on_support
    intro x hx
    have hxK := b.segment_steps s hs x hx
    rw [ih x.2 (b.segment_boundary s hs x hx) (fuel - x.1) (by (rw [Nat.succ_mul] at hf; omega))]
    apply congrArg
    funext y
    simp only [Nat.sub_sub]

/-- Once the corresponding source execution has finished, one uniform physical
fuel observes its exact output law and its all-path resource bounds. -/
theorem run_eq_segments_of_halted (b : Backend α sourceStep) (n : ℕ) (s : W.State)
    (hs : b.boundary s)
    (hhalt : ∀ z ∈ (b.segments n s).support, z.2.halted = true) :
    W.run b.wordSize b.program (n * b.maxSteps) s = (b.segments n s).map Prod.snd := by
  rw [b.segments_correct n s hs _ le_rfl]
  change _ = (b.segments n s).bind (fun z => PMF.pure z.2)
  apply bind_congr_on_support
  intro z hz
  exact FasterSVP.GDD26.WordRAM.runO_halted b.wordSize _ b.program _ z.2 (hhalt z hz)

theorem run_law (b : Backend α sourceStep) (n : ℕ) (s : W.State)
    (hs : b.boundary s)
    (hhalt : ∀ z ∈ (b.segments n s).support, z.2.halted = true) :
    (W.run b.wordSize b.program (n * b.maxSteps) s).map b.decode =
      sourceRun sourceStep n (b.decode s) := by
  rw [b.run_eq_segments_of_halted n s hs hhalt, PMF.map_comp]
  exact b.segments_law n s hs

theorem run_resources (b : Backend α sourceStep) (n : ℕ) (s : W.State)
    (hs : b.boundary s)
    (hhalt : ∀ z ∈ (b.segments n s).support, z.2.halted = true)
    (t : W.State) (ht : t ∈ (W.run b.wordSize b.program (n * b.maxSteps) s).support) :
    t.halted = true ∧ t.time ≤ s.time + n * b.maxSteps ∧
      t.peak ≤ max s.peak (b.wordSize * b.capacity) := by
  rw [b.run_eq_segments_of_halted n s hs hhalt] at ht
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  obtain ⟨htime, hpeak⟩ := b.segments_resources n s hs z hz
  have hsteps := b.segments_steps n s hs z hz
  exact ⟨hhalt z hz, by omega, hpeak⟩

/-- Any observable is transported by the SAME exact output distribution. -/
theorem observed_law (b : Backend α sourceStep) {β : Type*} (observe : α → β)
    (n : ℕ) (s : W.State) (hs : b.boundary s)
    (hhalt : ∀ z ∈ (b.segments n s).support, z.2.halted = true) :
    (W.run b.wordSize b.program (n * b.maxSteps) s).map (observe ∘ b.decode) =
      (sourceRun sourceStep n (b.decode s)).map observe := by
  rw [← PMF.map_comp, b.run_law n s hs hhalt]

end Backend
end LinftySVP.WordRAM
