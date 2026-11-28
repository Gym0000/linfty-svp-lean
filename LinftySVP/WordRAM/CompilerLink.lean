import LinftySVP.WordRAM.CompilerStep

/-! # Charged relocation and continuation into a linked serializer

Relocation changes code addresses only. A source halt becomes one real jump
to the continuation, preserving its original unit charge, memory, time and
peak. The terminal-law theorem uses the serializer's actual halting bound to
absorb the padding caused by early termination of the original computation.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler.Link

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary.Machine

def relocateInstr (offset exit : ℕ) : Instr → Instr
  | .jnz a target => .jnz a (offset + target)
  | .halt => .jnz oneReg exit
  | i => i

def relocateProgram (P : Program) (offset exit : ℕ) : Program :=
  P.map (relocateInstr offset exit)

@[simp] theorem relocateProgram_length (P : Program) (offset exit : ℕ) :
    (relocateProgram P offset exit).length = P.length := List.length_map _

/-- The linked machine keeps running when its original phase has halted. -/
def enter (offset exit : ℕ) (s : State) : State :=
  { s with pc := if s.halted then exit else offset + s.pc, halted := false }

private theorem bind_on_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp [hz]

theorem relocated_step (w offset exit : ℕ) (P C : Program)
    (hc : CallCodeAt C offset (relocateProgram P offset exit))
    (ho : P.OracleFree) (s : State) (ha : s.halted = false)
    (hp : s.pc < P.length) (hone : P[s.pc]? = some .halt → s.mem oneReg = 1) :
    step w C (enter offset exit s) = (step w P s).map (enter offset exit) := by
  obtain ⟨i, hi⟩ : ∃ i, P[s.pc]? = some i :=
    ⟨P[s.pc], List.getElem?_eq_some_iff.mpr ⟨hp, rfl⟩⟩
  have hmap : (relocateProgram P offset exit)[s.pc]? = some (relocateInstr offset exit i) := by
    simp [relocateProgram, List.getElem?_map, hi]
  have hcode : C[offset + s.pc]? = some (relocateInstr offset exit i) :=
    (hc s.pc (by simpa using hp)).trans hmap
  have horacle (a : ℕ) : i ≠ .oracle a := ho i (List.mem_of_getElem? hi) a
  cases i <;> first
    | exact False.elim (horacle _ rfl)
    | (have hone' : s.mem oneReg = 1 := hone hi
       simp [step, stepO, ha, hi, hcode, relocateInstr, enter, State.advance,
         Instr.exec, hone', PMF.pure_map, PMF.map_comp, Function.comp_def, Nat.add_assoc])
    | simp [step, stepO, ha, hi, hcode, relocateInstr, enter, State.advance,
        Instr.exec, PMF.pure_map, PMF.map_comp, Function.comp_def, Nat.add_assoc]
  all_goals split_ifs <;> rfl

/-- All active phase prefixes fetch an actual instruction. This excludes a
free out-of-code halt; the compiled backend supplies its explicit final halt.
The reserved one word is needed only for replacing those real halts by jumps. -/
def PrefixSafe (w : ℕ) (P : Program) (K : ℕ) (s : State) : Prop :=
  ∀ k < K, ∀ u ∈ (run w P k s).support, u.halted = false →
    u.pc < P.length ∧ (P[u.pc]? = some .halt → u.mem oneReg = 1)

theorem run_padding_of_halted (w : ℕ) (C : Program) (F extra : ℕ) (s : State)
    (hh : ∀ t ∈ (run w C F s).support, t.halted = true) :
    run w C (extra + F) s = run w C F s := by
  rw [Nat.add_comm extra F]
  change runO w noOracle C (F + extra) s = _
  rw [runO_add]
  change (run w C F s).bind (run w C extra) = _
  calc
    _ = (run w C F s).bind PMF.pure := by
      apply bind_on_support
      intro t ht
      exact runO_halted w noOracle C extra t (hh t ht)
    _ = _ := PMF.bind_pure _

private theorem successor_support (w : ℕ) (P : Program) (k : ℕ) (s u v : State)
    (hu : u ∈ (step w P s).support) (hv : v ∈ (run w P k u).support) :
    v ∈ (run w P (k + 1) s).support := by
  change v ∈ ((step w P s).bind (run w P k)).support
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨u, hu, hv⟩

/-- The actual linked run equals the original terminal law followed by the
actual continuation. No reset, free encoder or host-side state mutation is
performed. The continuation's fixed fuel is valid on every terminal branch. -/
theorem linked_run (w offset exit : ℕ) (P C : Program) (K F : ℕ) (s : State)
    (hc : CallCodeAt C offset (relocateProgram P offset exit))
    (ho : P.OracleFree) (hsafe : PrefixSafe w P K s)
    (hhalt : ∀ t ∈ (run w P K s).support, t.halted = true)
    (hfinish : ∀ t ∈ (run w P K s).support,
      ∀ u ∈ (run w C F (enter offset exit t)).support, u.halted = true) :
    run w C (K + F) (enter offset exit s) =
      (run w P K s).bind (fun t => run w C F (enter offset exit t)) := by
  induction K generalizing s with
  | zero => simp [run, runO]
  | succ K ih =>
    by_cases ha : s.halted = true
    · have hrun : run w P (K + 1) s = PMF.pure s := runO_halted _ _ _ _ _ ha
      rw [hrun, PMF.pure_bind]
      apply run_padding_of_halted
      intro u hu
      apply hfinish s (by rw [hrun]; exact (PMF.mem_support_pure_iff _ _).mpr rfl) u hu
    · have ha' : s.halted = false := by simpa using ha
      have hb := hsafe 0 (by omega) s ((PMF.mem_support_pure_iff _ _).mpr rfl) ha'
      have hsafe' (u : State) (hu : u ∈ (step w P s).support) : PrefixSafe w P K u := by
        intro k hk v hv ha
        exact hsafe (k + 1) (by omega) v (successor_support w P k s u v hu hv) ha
      have hhalt' (u : State) (hu : u ∈ (step w P s).support) :
          ∀ t ∈ (run w P K u).support, t.halted = true := by
        intro t ht
        exact hhalt t (successor_support w P K s u t hu ht)
      have hfinish' (u : State) (hu : u ∈ (step w P s).support) :
          ∀ t ∈ (run w P K u).support,
            ∀ v ∈ (run w C F (enter offset exit t)).support, v.halted = true := by
        intro t ht
        exact hfinish t (successor_support w P K s u t hu ht)
      change runO w noOracle C ((K + 1) + F) (enter offset exit s) = _
      rw [show K + 1 + F = (K + F) + 1 by omega]
      change (step w C (enter offset exit s)).bind (run w C (K + F)) =
        ((step w P s).bind (run w P K)).bind _
      rw [relocated_step w offset exit P C hc ho s ha' hb.1 hb.2, PMF.bind_map, PMF.bind_bind]
      apply bind_on_support
      intro u hu
      exact ih u (hsafe' u hu) (hhalt' u hu) (hfinish' u hu)

/-- One concrete instruction list. The caller's prefix is already compiled
with its continuation at `prefix.length`; the core's halts become jumps to
the serializer immediately following it. -/
def program (prologue core serializer : Program) : Program :=
  prologue ++ relocateProgram core prologue.length (prologue.length + core.length) ++ serializer

theorem core_at (prologue core serializer : Program) :
    CallCodeAt (program prologue core serializer) prologue.length
      (relocateProgram core prologue.length (prologue.length + core.length)) := by
  intro j hj
  simp only [program, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

theorem serializer_at (prologue core serializer : Program) :
    CallCodeAt (program prologue core serializer) (prologue.length + core.length) serializer := by
  intro j hj
  simp only [program]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_append, relocateProgram_length]
  rw [show prologue.length + core.length + j - (prologue.length + core.length) = j by omega]

theorem relocateProgram_oracleFree (P : Program) (offset exit : ℕ) (ho : P.OracleFree) :
    (relocateProgram P offset exit).OracleFree := by
  intro i hi a he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have hjfree := ho j hj a
  cases j <;> simp_all [relocateInstr]

theorem program_oracleFree (prologue core serializer : Program)
    (hi : prologue.OracleFree) (hc : core.OracleFree) (ho : serializer.OracleFree) :
    (program prologue core serializer).OracleFree := by
  intro i h a
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact hi i h a
    · exact relocateProgram_oracleFree core _ _ hc i h a
  · exact ho i h a

theorem program_run (w : ℕ) (prologue core serializer : Program) (K F : ℕ) (s : State)
    (ho : core.OracleFree) (hsafe : PrefixSafe w core K s)
    (hhalt : ∀ t ∈ (run w core K s).support, t.halted = true)
    (hfinish : ∀ t ∈ (run w core K s).support,
      ∀ u ∈ (run w (program prologue core serializer) F
        (enter prologue.length (prologue.length + core.length) t)).support,
        u.halted = true) :
    run w (program prologue core serializer) (K + F)
      (enter prologue.length (prologue.length + core.length) s) =
      (run w core K s).bind (fun t => run w (program prologue core serializer) F
        (enter prologue.length (prologue.length + core.length) t)) :=
  linked_run w _ _ core _ K F s (core_at prologue core serializer) ho hsafe hhalt hfinish

/-- The prologue reaches the relocated core entry by actual execution of the
same program. This identity is a complete three-phase composition law. -/
theorem prologue_core_serializer (w : ℕ) (prologue core serializer : Program)
    (I K F : ℕ) (initial s : State)
    (hinput : run w (program prologue core serializer) I initial =
      PMF.pure (enter prologue.length (prologue.length + core.length) s))
    (ho : core.OracleFree) (hsafe : PrefixSafe w core K s)
    (hhalt : ∀ t ∈ (run w core K s).support, t.halted = true)
    (hfinish : ∀ t ∈ (run w core K s).support,
      ∀ u ∈ (run w (program prologue core serializer) F
        (enter prologue.length (prologue.length + core.length) t)).support,
        u.halted = true) :
    run w (program prologue core serializer) (I + K + F) initial =
      (run w core K s).bind (fun t => run w (program prologue core serializer) F
        (enter prologue.length (prologue.length + core.length) t)) := by
  rw [Nat.add_assoc]
  change runO w noOracle _ (I + (K + F)) initial = _
  rw [runO_add]
  change (run w (program prologue core serializer) I initial).bind _ = _
  rw [hinput, PMF.pure_bind]
  exact program_run w prologue core serializer K F s ho hsafe hhalt hfinish

end LinftySVP.WordRAM.Compiler.Link
