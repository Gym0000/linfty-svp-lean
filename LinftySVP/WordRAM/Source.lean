import LinftySVP.WordRAM.Simulation

/-! # The public integer RAM with resource counters erased

This is an independent source transition, not a target-state observation used
to define source execution. Only out-of-range PCs are canonically identified
with the source code length. The theorem transports the entire actual source
PMF, preserving input data, output observations and fair random choices.
-/

noncomputable section

namespace LinftySVP.WordRAM.Source

open Algorithm

structure Configuration where
  pc : ℕ
  mem : Algorithm.Memory
  halted : Bool
  deriving DecidableEq

def normalize (P : Algorithm.Program) (s : Algorithm.State) : Configuration :=
  ⟨min P.length s.pc, s.mem, s.halted⟩

def advance (P : Algorithm.Program) (pc : ℕ) (m : Algorithm.Memory) (halted : Bool) : Configuration :=
  ⟨min P.length pc, m, halted⟩

def step (P : Algorithm.Program) (s : Configuration) : PMF Configuration :=
  if s.halted then PMF.pure s else
  match P[s.pc]? with
  | none => PMF.pure { s with halted := true }
  | some .halt => PMF.pure { s with halted := true }
  | some (.randBit destination) => Algorithm.coin.map fun bit =>
      advance P (s.pc + 1) (s.mem.update destination (if bit then 1 else 0)) false
  | some i =>
      let r := i.exec s.pc s.mem
      PMF.pure (advance P r.1 r.2 false)

def run (P : Algorithm.Program) : ℕ → Configuration → PMF Configuration :=
  Backend.sourceRun (step P)

private theorem none_at_length (P : Algorithm.Program) : P[P.length]? = none :=
  List.getElem?_eq_none (le_refl _)

theorem step_law (P : Algorithm.Program) (s : Algorithm.State) :
    (Algorithm.step P s).map (normalize P) = step P (normalize P s) := by
  cases hh : s.halted with
  | true => simp [Algorithm.step, FasterSVP.RAM.step, step, normalize, hh, PMF.pure_map]
  | false =>
    by_cases hp : s.pc < P.length
    · have hn : min P.length s.pc = s.pc := Nat.min_eq_right hp.le
      cases hi : P[s.pc]? with
      | none =>
        simp [Algorithm.step, FasterSVP.RAM.step, step, normalize, hh, hn, hi, PMF.pure_map]
      | some i =>
        cases i <;>
          simp [Algorithm.step, FasterSVP.RAM.step, step, normalize, hh, hn, hi,
            PMF.pure_map, PMF.map_comp, Function.comp_def, advance, FasterSVP.RAM.State.advance]
    · have hge : P.length ≤ s.pc := by omega
      have hi : P[s.pc]? = none := List.getElem?_eq_none hge
      simp [Algorithm.step, FasterSVP.RAM.step, step, normalize, hh, Nat.min_eq_left hge, hi,
        none_at_length, PMF.pure_map]

private theorem bind_on_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp [hz]

theorem run_law (P : Algorithm.Program) (fuel : ℕ) (s : Algorithm.State) :
    (Algorithm.run P fuel s).map (normalize P) = run P fuel (normalize P s) := by
  induction fuel generalizing s with
  | zero => simp [Algorithm.run, FasterSVP.RAM.run, run, Backend.sourceRun, PMF.pure_map]
  | succ n ih =>
    change ((Algorithm.step P s).bind (Algorithm.run P n)).map (normalize P) = _
    rw [PMF.map_bind]
    calc
      _ = (Algorithm.step P s).bind (fun u => run P n (normalize P u)) := by
        apply bind_on_support
        intro u hu
        exact ih u
      _ = ((Algorithm.step P s).map (normalize P)).bind (run P n) := by
        simp only [PMF.bind_map, Function.comp_def]
      _ = _ := by
        rw [step_law]
        rfl

theorem observed_law (P : Algorithm.Program) (fuel : ℕ) (s : Algorithm.State)
    {α : Type*} (observe : Bool → Algorithm.Memory → α) :
    (Algorithm.run P fuel s).map (fun t => observe t.halted t.mem) =
      (run P fuel (normalize P s)).map (fun t => observe t.halted t.mem) := by
  rw [← run_law, PMF.map_comp]
  rfl

end LinftySVP.WordRAM.Source
