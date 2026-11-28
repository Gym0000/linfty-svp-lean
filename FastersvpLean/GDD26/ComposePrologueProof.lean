import FastersvpLean.GDD26.ComposePrologue
import FastersvpLean.GDD26.ComposeProgram
import FastersvpLean.GDD26.ComposeSim
import FastersvpLean.GDD26.ComposeBase

/-!
# Executable input relocation

## Modelling notes

The natural-address RAM, word operations, and full address-range peak counter are
unchanged. The executable prologue is checked against an arbitrary continuation.
Appendix C.1.1 gives no numbered operational copy lemma; theorem docstrings quote
its computational model without assigning an invented lemma number.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace FasterSVP.GDD26.WordRAM.Compose

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
A write preserves an address-range bound when its nonzero destination fits. -/
theorem prologue_usedCells_update {m : ℕ →₀ ℕ} {B a v : ℕ}
    (hm : usedCells m ≤ B) (hv : v ≠ 0 → a < B) :
    usedCells (m.update a v) ≤ B := by
  apply (usedCells_le_iff _ _).mpr
  intro b hb
  by_cases hba : b = a
  · subst b
    exact hv (by simpa using hb)
  · exact (usedCells_le_iff _ _).mp hm b (by simpa [Finsupp.update_apply, hba] using hb)

/-- Memory outside the low protected cells after all original cells above `i+5`
have been relocated in descending order. -/
def inputLoopValue (m : ℕ →₀ ℕ) (i a : ℕ) : ℕ :=
  if a ≤ i + 5 then m a
  else if a % 3 = 0 ∧ i + 5 < a / 3 then m (a / 3) else 0

/-- Loop boundary invariant, allowing cell 4 to hold any temporary value. -/
def InputLoopRel (m : ℕ →₀ ℕ) (i : ℕ) (M : ℕ →₀ ℕ) : Prop :=
  M 0 = m 0 ∧ M 1 = inputPrefixValue m ∧ M 2 = i ∧ M 5 = 1 ∧
    ∀ a, 5 < a → M a = inputLoopValue m i a

/-- Appendix C.1.1: "Bounds hold on every execution."
One descending move preserves the exact unprocessed source and processed caller cells. -/
theorem inputLoopValue_move (m : ℕ →₀ ℕ) (i : ℕ) (hi : 0 < i)
    (M : ℕ →₀ ℕ) (hM : InputLoopRel m i M) :
    InputLoopRel m (i - 1)
      ((((M.update (3 * i + 15) (M (i + 5))).update (i + 5) 0).update 4 0).update
        2 (i - 1)) := by
  rcases hM with ⟨h0, h1, h2, h5, hhigh⟩
  have hsource : M (i + 5) = m (i + 5) := by
    rw [hhigh _ (by omega)]
    simp [inputLoopValue]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Finsupp.update_apply, show 0 ≠ i + 5 by omega,
      show 0 ≠ 3 * i + 15 by omega] using h0
  · simpa [Finsupp.update_apply, show 1 ≠ i + 5 by omega,
      show 1 ≠ 3 * i + 15 by omega] using h1
  · simp
  · simpa [Finsupp.update_apply, show 5 ≠ i + 5 by omega,
      show 5 ≠ 3 * i + 15 by omega, show i ≠ 0 by omega] using h5
  · intro a ha
    simp only [Finsupp.update_apply, show a ≠ 2 by omega, show a ≠ 4 by omega,
      if_false]
    by_cases hs : a = i + 5
    · subst a
      simp only [if_true]
      have hsmall : ¬((i + 5) % 3 = 0 ∧ i - 1 + 5 < (i + 5) / 3) := by omega
      simp [inputLoopValue, show ¬i + 5 ≤ i - 1 + 5 by omega, hsmall]
    · by_cases hd : a = 3 * i + 15
      · subst a
        rw [if_neg hs, if_pos rfl, hsource]
        simp only [inputLoopValue, show ¬3 * i + 15 ≤ i - 1 + 5 by omega,
          if_false]
        have hdiv : (3 * i + 15) / 3 = i + 5 := by omega
        have hmod : (3 * i + 15) % 3 = 0 := by omega
        simp [hdiv, hmod, show i - 1 + 5 < i + 5 by omega]
      · rw [if_neg hs, if_neg hd, hhigh a ha]
        unfold inputLoopValue
        split_ifs <;> first | rfl | omega

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
Only the original nonzero sources can create nonzero caller destinations. -/
theorem inputLoopRel_store_bound (m : ℕ →₀ ℕ) (i : ℕ) (hi : 0 < i)
    (M : ℕ →₀ ℕ) (hM : InputLoopRel m i M) :
    M (i + 5) ≠ 0 → 3 * i + 15 < 3 * usedCells m + 18 := by
  intro hn
  have hs : M (i + 5) = m (i + 5) := by
    rw [hM.2.2.2.2 _ (by omega)]
    simp [inputLoopValue]
  have hc := (usedCells_le_iff m (usedCells m)).mp le_rfl (i + 5) (by simpa [hs] using hn)
  omega

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
A memory bound at every finite prefix bounds the executable peak counter. -/
theorem prologue_iterate_peak_le (w : ℕ) (P : Program) (s : State) (n B : ℕ)
    (hp : s.peak ≤ w * B)
    (hm : ∀ j ≤ n, usedCells (((stepFn w noOracle P)^[j] s).mem) ≤ B) :
    ((stepFn w noOracle P)^[n] s).peak ≤ w * B := by
  induction n with
  | zero => exact hp
  | succ n ih =>
      have hp' := ih (fun j hj => hm j (by omega))
      have hm' := hm (n + 1) le_rfl
      rw [Function.iterate_succ_apply'] at hm' ⊢
      let t := (stepFn w noOracle P)^[n] s
      change t.peak ≤ w * B at hp'
      change usedCells (stepFn w noOracle P t).mem ≤ B at hm'
      change (stepFn w noOracle P t).peak ≤ w * B
      cases hh : t.halted with
      | true => simpa [stepFn, hh] using hp'
      | false =>
          cases hi : P[t.pc]? with
          | none => simpa [stepFn, hh, hi] using hp'
          | some i =>
              have hm'' : spaceBits w (stepFn w noOracle P t).mem ≤ w * B :=
                Nat.mul_le_mul_left w hm'
              cases i <;> simpa [stepFn, hh, hi, State.advance] using max_le hp' hm''

local macro "prologue_bound_mem" : tactic => `(tactic|
  repeat' first
    | assumption
    | apply prologue_usedCells_update
    | (intro hn; first | omega | solve_by_elim))

/-- Appendix C.1.1: "Time counts word operations."
The positive test and descending body take seven steps and preserve the input invariant. -/
theorem inputPrologue_loop_step (w next : ℕ) (post : Program) (s : State)
    (m : ℕ →₀ ℕ) (i : ℕ) (hi : 0 < i)
    (hpc : s.pc = 12) (hh : s.halted = false) (hM : InputLoopRel m i s.mem)
    (hm : usedCells s.mem ≤ 3 * usedCells m + 18)
    (hp : s.peak ≤ w * (3 * usedCells m + 18)) :
    let t := (stepFn w noOracle (inputPrologue next ++ post))^[7] s
    t.pc = 12 ∧ t.halted = false ∧ t.time = s.time + 7 ∧
      InputLoopRel m (i - 1) t.mem ∧
      usedCells t.mem ≤ 3 * usedCells m + 18 ∧
      t.peak ≤ w * (3 * usedCells m + 18) := by
  have h2 := hM.2.2.1
  have h5 := hM.2.2.2.1
  have hnz : s.mem 2 ≠ 0 := by omega
  have hd5 : 3 * i + 15 ≠ 5 := by omega
  have h14 : (stepFn w noOracle (inputPrologue next ++ post) s).pc = 14 := by
    simp [stepFn, hpc, hh, inputPrologue, packInputPrefix, Instr.exec, State.advance, hnz]
  have hh14 : (stepFn w noOracle (inputPrologue next ++ post) s).halted = false := by
    simp [stepFn, hpc, hh, inputPrologue, packInputPrefix, Instr.exec, State.advance, hnz]
  have he : (stepFn w noOracle (inputPrologue next ++ post) s).mem = s.mem := by
    simp [stepFn, hpc, hh, inputPrologue, packInputPrefix, Instr.exec, State.advance, hnz]
  have ht : (stepFn w noOracle (inputPrologue next ++ post) s).time = s.time + 1 := by
    simp [stepFn, hpc, hh, inputPrologue, packInputPrefix, Instr.exec, State.advance, hnz]
  have hb := inputPrologue_loop_body w next post
    (stepFn w noOracle (inputPrologue next ++ post) s) h14 hh14 (by simpa [he] using h5)
      (by simpa [he, h2] using hi)
  have hiter : (stepFn w noOracle (inputPrologue next ++ post))^[7] s =
      (stepFn w noOracle (inputPrologue next ++ post))^[6]
        (stepFn w noOracle (inputPrologue next ++ post) s) := by
    exact Function.iterate_succ_apply _ _ _
  have heffect := hb.2.2.2
  rw [he, h2] at heffect
  have hstore := inputLoopRel_store_bound m i hi s.mem hM
  have hmemall : ∀ j ≤ 7,
      usedCells (((stepFn w noOracle (inputPrologue next ++ post))^[j] s).mem) ≤
        3 * usedCells m + 18 := by
    intro j hj
    interval_cases j <;>
      simp (config := { maxSteps := 1000000 }) [Function.iterate_succ_apply, stepFn, inputPrologue, packInputPrefix,
        hpc, hh, Instr.exec, State.advance, Finsupp.update_apply, h2, h5,
        show i ≠ 0 by omega, (by omega), (by omega), (by omega), (by omega), (by omega), hd5] <;>
      prologue_bound_mem
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, hmemall 7 le_rfl,
    prologue_iterate_peak_le w _ s 7 _ hp hmemall⟩
  · rw [hiter]
    exact hb.1
  · rw [hiter]
    exact hb.2.1
  · rw [hiter, hb.2.2.1, ht] <;> omega
  · rw [hiter, heffect]
    exact inputLoopValue_move m i hi s.mem hM

/-- Appendix C.1.1: "Time counts word operations."
The four setup instructions copy the header and prepare the descending counter. -/
theorem inputPrologue_setup (w next : ℕ) (hw : 5 ≤ w) (post : Program)
    (s : State) (n : ℕ) (hpc : s.pc = 8) (hh : s.halted = false)
    (ht : s.time = 8) (h0 : s.mem 0 = n) :
    let t := (stepFn w noOracle (inputPrologue next ++ post))^[4] s
    t.pc = 12 ∧ t.halted = false ∧ t.time = 12 ∧
      t.mem = ((s.mem.update 2 (n - 5)).update 4 5).update 5 1 := by
  have hpow : 32 ≤ 2 ^ w := by
    calc 32 = 2 ^ 5 := by norm_num
         _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hmod5 : 5 % 2 ^ w = 5 := Nat.mod_eq_of_lt (by omega)
  have hmod1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  dsimp only
  simp [Function.iterate_succ_apply, stepFn, inputPrologue, packInputPrefix,
    hpc, hh, ht, h0, Instr.exec, State.advance, Finsupp.update_apply, hmod5, hmod1]
  ext a
  simp only [Finsupp.update_apply]
  split_ifs <;> simp_all

set_option maxHeartbeats 2000000 in
/-- Appendix C.1.1: "Bounds hold on every execution."
The protected prefix and four setup instructions establish the descending-loop invariant. -/
theorem inputPrologue_initialize (w next : ℕ) (hw : 5 ≤ w) (post : Program)
    (x : List Bool) :
    let m := loadInput x
    let t := (stepFn w noOracle (inputPrologue next ++ post))^[12] (init w m)
    t.pc = 12 ∧ t.halted = false ∧ t.time = 12 ∧
      InputLoopRel m (x.length - 5) t.mem ∧
      usedCells t.mem ≤ 3 * usedCells m + 18 ∧
      t.peak ≤ w * (3 * usedCells m + 18) := by
  let m := loadInput x
  let f := stepFn w noOracle (inputPrologue next ++ post)
  let r := f^[8] (init w m)
  have hcode : packInputPrefix ++ ((inputPrologue next).drop 8 ++ post) =
      inputPrologue next ++ post := by
    simp [inputPrologue, packInputPrefix]
  have hpack := packInputPrefix_run w hw ((inputPrologue next).drop 8 ++ post)
    (init w m) rfl rfl (fun a ha hb => loadInput_positive_le_one x a ha)
  rw [hcode] at hpack
  change r.pc = 8 ∧ r.halted = false ∧ r.time = 0 + 8 ∧
    r.mem 1 = inputPrefixValue m ∧ ∀ a, a ≠ 1 → r.mem a = m a at hpack
  have h0 : r.mem 0 = x.length := by simpa [m] using hpack.2.2.2.2 0 (by omega)
  have he : f^[12] (init w m) = f^[4] r := by
    simpa only [r, f] using (Function.iterate_add_apply
      (stepFn w noOracle (inputPrologue next ++ post)) 4 8 (init w m))
  have hsetup := inputPrologue_setup w next hw post r x.length
    hpack.1 hpack.2.1 hpack.2.2.1 h0
  have hm : usedCells m ≤ 3 * usedCells m + 18 := by omega
  have hmemall : ∀ j ≤ 12,
      usedCells ((f^[j] (init w m)).mem) ≤ 3 * usedCells m + 18 := by
    intro j hj
    interval_cases j <;>
      simp (config := { maxSteps := 1000000 }) [f, Function.iterate_succ_apply, stepFn, inputPrologue, packInputPrefix,
        init, Instr.exec, State.advance] <;>
      prologue_bound_mem
  have hloop : InputLoopRel m (x.length - 5) (f^[12] (init w m)).mem := by
    rw [he, hsetup.2.2.2]
    refine ⟨?_, ?_, by simp, by simp, ?_⟩
    · simp [Finsupp.update_apply, hpack.2.2.2.2 0 (by omega)]
    · simp [Finsupp.update_apply, hpack.2.2.2.1]
    · intro a ha
      rw [Finsupp.update_apply, if_neg (by omega), Finsupp.update_apply,
        if_neg (by omega), Finsupp.update_apply, if_neg (by omega),
        hpack.2.2.2.2 a (by omega)]
      unfold inputLoopValue
      split_ifs with hc hd
      · rfl
      · have hmzero : m a = 0 := by
          obtain ⟨j, rfl⟩ : ∃ j, a = 1 + j := ⟨a - 1, by omega⟩
          exact loadInput_bit_of_le x j (by omega)
        have hqzero : m (a / 3) = 0 := by
          obtain ⟨j, hj⟩ : ∃ j, a / 3 = 1 + j := ⟨a / 3 - 1, by omega⟩
          rw [hj]
          exact loadInput_bit_of_le x j (by omega)
        rw [hmzero, hqzero]
      · obtain ⟨j, rfl⟩ : ∃ j, a = 1 + j := ⟨a - 1, by omega⟩
        exact loadInput_bit_of_le x j (by omega)
  dsimp only
  change (f^[12] (init w m)).pc = _ ∧ _
  refine ⟨by rw [he]; exact hsetup.1, by rw [he]; exact hsetup.2.1,
    by rw [he]; exact hsetup.2.2.1, hloop, hmemall 12 le_rfl, ?_⟩
  exact prologue_iterate_peak_le w _ (init w m) 12 _
    (by simpa [init, spaceBits] using Nat.mul_le_mul_left w hm) hmemall

/-- Appendix C.1.1: "Every loop, list, dictionary, numerical call, and work
counter has a deterministic cap."
The descending copy performs exactly seven instructions for each remaining source. -/
theorem inputPrologue_loop_run (w next : ℕ) (post : Program) (s : State)
    (m : ℕ →₀ ℕ) (i : ℕ)
    (hpc : s.pc = 12) (hh : s.halted = false) (hM : InputLoopRel m i s.mem)
    (hm : usedCells s.mem ≤ 3 * usedCells m + 18)
    (hp : s.peak ≤ w * (3 * usedCells m + 18)) :
    let t := (stepFn w noOracle (inputPrologue next ++ post))^[7 * i] s
    t.pc = 12 ∧ t.halted = false ∧ t.time = s.time + 7 * i ∧
      InputLoopRel m 0 t.mem ∧
      usedCells t.mem ≤ 3 * usedCells m + 18 ∧
      t.peak ≤ w * (3 * usedCells m + 18) := by
  induction i generalizing s with
  | zero =>
      dsimp only [Nat.mul_zero, Function.iterate_zero_apply, Nat.add_zero]
      exact ⟨hpc, hh, rfl, hM, hm, hp⟩
  | succ i ih =>
      obtain ⟨hc, hh', ht, hM', hm', hp'⟩ :=
        inputPrologue_loop_step w next post s m (i + 1) (by omega) hpc hh hM hm hp
      have hr := ih _ hc hh' (by simpa using hM') hm' hp'
      have he : (stepFn w noOracle (inputPrologue next ++ post))^[7 * (i + 1)] s =
          (stepFn w noOracle (inputPrologue next ++ post))^[7 * i]
            ((stepFn w noOracle (inputPrologue next ++ post))^[7] s) := by
        rw [show 7 * (i + 1) = 7 * i + 7 by omega, Function.iterate_add_apply]
      dsimp only
      rw [he]
      refine ⟨hr.1, hr.2.1, ?_, hr.2.2.2⟩
      rw [hr.2.2.1, ht]
      omega

/-- The exact complete physical image after input relocation, including its only
nonzero scratch cell. -/
def InputReady (m M : ℕ →₀ ℕ) : Prop :=
  LaneRel 0 m M ∧ LaneRel 1 0 M ∧ M 2 = 1 ∧
    ∀ a, 1 ≤ a → M (laneAddr 2 a) = 0

/-- The nonbranching instructions used in fixed low-memory prologue blocks. -/
def PrologueLowInstr : Instr → Prop
  | .const d _ | .add d _ _ | .sub d _ _ | .div d _ _ | .mod d _ _ | .load d _ _ _ => d < 18
  | .store _ sc o _ => sc = 0 ∧ o < 18
  | _ => False

/-- Appendix C.1.1: "Time counts word operations."
A low straight-line instruction advances once and preserves a low-region envelope. -/
theorem prologue_low_exec (w pc B : ℕ) (i : Instr) (hi : PrologueLowInstr i)
    (m : ℕ →₀ ℕ) (hm : usedCells m ≤ B) (hB : 18 ≤ B) :
    Ordinary i ∧ (i.exec w pc m).1 = pc + 1 ∧ usedCells (i.exec w pc m).2 ≤ B := by
  cases i <;> simp only [PrologueLowInstr] at hi
  case store a sc o v =>
    rcases hi with ⟨hsc, ho⟩
    subst sc
    refine ⟨by simp [Ordinary], by simp [Instr.exec], ?_⟩
    simpa only [Instr.exec, Nat.zero_mul, Nat.zero_add, Prod.snd] using
      prologue_usedCells_update hm (a := o) (v := m v) (fun _ => by omega)
  all_goals try contradiction
  all_goals refine ⟨by simp [Ordinary], by simp [Instr.exec], ?_⟩
  all_goals simp only [Instr.exec, Nat.zero_mul, Nat.zero_add, Prod.snd]
  all_goals exact prologue_usedCells_update hm (fun _ => by omega)

/-- Appendix C.1.1: "Every loop, list, dictionary, numerical call, and work
counter has a deterministic cap."
A finite block of low straight-line instructions preserves the envelope at every prefix. -/
theorem prologue_low_run (w : ℕ) (P : Program) (start n B : ℕ) (s : State)
    (hcode : ∀ j < n, ∃ i, P[start + j]? = some i ∧ PrologueLowInstr i)
    (hpc : s.pc = start) (hh : s.halted = false) (hm : usedCells s.mem ≤ B)
    (hB : 18 ≤ B) :
    ∀ k ≤ n, let t := (stepFn w noOracle P)^[k] s
      t.pc = start + k ∧ t.halted = false ∧ usedCells t.mem ≤ B := by
  intro k hk
  induction k with
  | zero => simpa using And.intro hpc (And.intro hh hm)
  | succ k ih =>
      obtain ⟨hc, hh', hm'⟩ := ih (by omega)
      obtain ⟨i, hi, hlow⟩ := hcode k (by omega)
      let t := (stepFn w noOracle P)^[k] s
      change t.pc = start + k at hc
      change t.halted = false at hh'
      change usedCells t.mem ≤ B at hm'
      have hi' : P[t.pc]? = some i := by rw [hc]; exact hi
      obtain ⟨hreg, hnext, hmem⟩ := prologue_low_exec w t.pc B i hlow t.mem hm' hB
      rw [Function.iterate_succ_apply']
      change (stepFn w noOracle P t).pc = start + (k + 1) ∧ _
      rw [stepFn_of_ordinary w noOracle P t i hh' hi' hreg]
      exact ⟨by simpa [State.advance, hc, Nat.add_assoc] using hnext,
        rfl, hmem⟩

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
After the zero test, all remaining writes have fixed destinations below eighteen. -/
theorem inputPrologue_finish_mem_bounds (w next : ℕ) (post : Program) (s : State) (B : ℕ)
    (hpc : s.pc = 12) (hh : s.halted = false) (h2 : s.mem 2 = 0) (h5 : s.mem 5 = 1)
    (hm : usedCells s.mem ≤ B) (hB : 18 ≤ B) :
    ∀ j ≤ 22, usedCells (((stepFn w noOracle (inputPrologue next ++ post))^[j] s).mem) ≤ B := by
  let f := stepFn w noOracle (inputPrologue next ++ post)
  have hhead : (f^[2] s).pc = 20 ∧ (f^[2] s).halted = false ∧ (f^[2] s).mem = s.mem := by
    simp [f, Function.iterate_succ_apply, stepFn, inputPrologue, packInputPrefix,
      hpc, hh, h2, h5, Instr.exec, State.advance]
  have hcode : ∀ j < 19, ∃ i,
      (inputPrologue next ++ post)[20 + j]? = some i ∧ PrologueLowInstr i := by
    intro j hj
    interval_cases j <;> simp [inputPrologue, packInputPrefix, PrologueLowInstr]
  have hr := prologue_low_run w (inputPrologue next ++ post) 20 19 B (f^[2] s)
    hcode hhead.1 hhead.2.1 (by rw [hhead.2.2]; exact hm) hB
  intro j hj
  by_cases hj2 : j ≤ 1
  · interval_cases j <;> simp [f, Function.iterate_succ_apply, stepFn,
      inputPrologue, packInputPrefix, hpc, hh, h2, h5, Instr.exec, State.advance, hm]
  · by_cases hj21 : j ≤ 21
    · have he : f^[j] s = f^[j - 2] (f^[2] s) := by
        rw [← Function.iterate_add_apply, show j - 2 + 2 = j by omega]
      rw [he]
      exact (hr (j - 2) (by omega)).2.2
    · have hj22 : j = 22 := by omega
      subst j
      have hr19 := hr 19 le_rfl
      have he : f^[22] s = f (f^[19] (f^[2] s)) := by
        rw [show 22 = 21 + 1 by omega, Function.iterate_succ_apply',
          show 21 = 19 + 2 by omega, Function.iterate_add_apply]
      rw [he]
      have hfetch : (inputPrologue next ++ post)[(f^[19] (f^[2] s)).pc]? =
          some (.jnz 2 next) := by
        rw [hr19.1]
        rfl
      change usedCells (stepFn w noOracle (inputPrologue next ++ post)
        (f^[19] (f^[2] s))).mem ≤ B
      rw [stepFn_of_ordinary w noOracle (inputPrologue next ++ post)
        (f^[19] (f^[2] s)) (.jnz 2 next) hr19.2.1 hfetch (by simp [Ordinary])]
      exact hr19.2.2

set_option maxHeartbeats 2000000 in
/-- Appendix C.1.1: "Time counts word operations."
The executable final decoding has exactly its specified finite sequence of writes. -/
theorem inputPrologue_finish_effect (w next : ℕ) (hw : 5 ≤ w) (post : Program)
    (s : State) (m : ℕ →₀ ℕ)
    (hbits : ∀ a, 1 ≤ a → a ≤ 5 → m a ≤ 1)
    (hpc : s.pc = 12) (hh : s.halted = false) (hM : InputLoopRel m 0 s.mem) :
    ((stepFn w noOracle (inputPrologue next ++ post))^[22] s).mem =
      (((((((((s.mem.update 15 (m 5)).update 12 (m 4)).update 9 (m 3)).update
        6 (m 2)).update 3 (m 1)).update 1 0).update 4 0).update 5 0).update 2 1) := by
  have h2 := hM.2.2.1
  have h5 := hM.2.2.2.1
  have h1 := hM.2.1
  have hpow : 32 ≤ 2 ^ w := by
    calc 32 = 2 ^ 5 := by norm_num
         _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have htwo : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt (by omega)
  have hone : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have hpack : inputPrefixValue m < 32 := inputPrefixValue_lt (w := 5) (by omega) m hbits
  have htop : inputPrefixValue m / 32 = 0 := Nat.div_eq_of_lt hpack
  have hd1 := inputPrefixValue_decode m hbits 1 (by omega) (by omega)
  have hd2 := inputPrefixValue_decode m hbits 2 (by omega) (by omega)
  have hd3 := inputPrefixValue_decode m hbits 3 (by omega) (by omega)
  have hd4 := inputPrefixValue_decode m hbits 4 (by omega) (by omega)
  have hd5 := inputPrefixValue_decode m hbits 5 (by omega) (by omega)
  norm_num at hd1 hd2 hd3 hd4 hd5
  let f := stepFn w noOracle (inputPrologue next ++ post)
  let t := f^[22] s
  change t.mem = _
  dsimp [t, f]
  simp (config := { maxSteps := 1000000 }) [Function.iterate_succ_apply, stepFn, inputPrologue, packInputPrefix,
    hpc, hh, h1, h2, h5, Instr.exec, State.advance, Finsupp.update_apply,
    htwo, hone, Nat.div_div_eq_div_mul, hd1, hd2, hd3, hd4, hd5, htop]
  ext a
  simp only [Finsupp.update_apply]
  split_ifs <;> simp_all

set_option maxHeartbeats 1000000 in
/-- Appendix C.1.1: "Time counts word operations."
The zero test and finite decoding route execute twenty-two instructions. -/
theorem inputPrologue_finish_control (w next : ℕ) (hw : 5 ≤ w) (post : Program)
    (s : State) (hpc : s.pc = 12) (hh : s.halted = false)
    (h2 : s.mem 2 = 0) (h5 : s.mem 5 = 1) :
    let t := (stepFn w noOracle (inputPrologue next ++ post))^[22] s
    t.pc = next ∧ t.halted = false ∧ t.time = s.time + 22 := by
  have hpow : 32 ≤ 2 ^ w := by
    calc 32 = 2 ^ 5 := by norm_num
         _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hone : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  dsimp only
  simp (config := { maxSteps := 1000000 }) [Function.iterate_succ_apply,
    stepFn, inputPrologue, packInputPrefix, hpc, hh, h2, h5, Instr.exec,
    State.advance, Finsupp.update_apply, hone]

/-- Appendix C.1.1: "Bounds hold on every execution."
The decoded memory establishes the complete caller, subroutine, and scratch frame. -/
theorem inputPrologue_decoded_ready (m M N : ℕ →₀ ℕ) (hM : InputLoopRel m 0 M)
    (heffect : N =
      (((((((((M.update 15 (m 5)).update 12 (m 4)).update 9 (m 3)).update
        6 (m 2)).update 3 (m 1)).update 1 0).update 4 0).update 5 0).update 2 1)) :
    InputReady m N := by
  have hhigh : ∀ a, 5 < a → M a =
      if a % 3 = 0 ∧ 5 < a / 3 then m (a / 3) else 0 := by
    intro a ha
    simpa [inputLoopValue, show ¬a ≤ 0 + 5 by omega] using hM.2.2.2.2 a ha
  change InputReady m N
  rw [heffect]
  refine ⟨?_, ?_, by simp, ?_⟩
  · intro a
    rcases Nat.lt_or_ge a 6 with ha | ha
    · interval_cases a <;> simp [laneAddr, hM.1]
    · have haddr : 5 < laneAddr 0 a := by simp [laneAddr] <;> omega
      simpa [Finsupp.update_apply, laneAddr, show 5 < a by omega,
        show 3 * a ≠ 15 by omega, show 3 * a ≠ 12 by omega,
        show 3 * a ≠ 9 by omega, show 3 * a ≠ 6 by omega,
        show 3 * a ≠ 3 by omega, show 3 * a ≠ 1 by omega,
        show 3 * a ≠ 4 by omega, show 3 * a ≠ 5 by omega,
        show 3 * a ≠ 2 by omega] using hhigh (laneAddr 0 a) haddr
  · intro a
    by_cases ha : a ≤ 1
    · interval_cases a <;> simp [laneAddr]
    · have haddr : 5 < laneAddr 1 a := by simp [laneAddr] <;> omega
      have hmod : laneAddr 1 a % 3 ≠ 0 := by simp [laneAddr] <;> omega
      have hs := hhigh (laneAddr 1 a) haddr
      simp only [hmod, false_and, ↓reduceIte] at hs
      simp only [laneAddr] at hs
      simp only [laneAddr, Finsupp.update_apply]
      split_ifs <;> first | exact hs | omega
  · intro a ha
    by_cases ha1 : a = 1
    · subst a
      simp [laneAddr]
    · have haddr : 5 < laneAddr 2 a := by simp [laneAddr] <;> omega
      have hmod : laneAddr 2 a % 3 ≠ 0 := by simp [laneAddr] <;> omega
      have hs := hhigh (laneAddr 2 a) haddr
      simp only [hmod, false_and, ↓reduceIte] at hs
      simp only [laneAddr] at hs
      simp only [laneAddr, Finsupp.update_apply]
      split_ifs <;> first | exact hs | omega

/-- Appendix C.1.1: "Time counts word operations."
The final zero test, five-bit decoding, and jump take twenty-two instructions. -/
theorem inputPrologue_finish (w next : ℕ) (hw : 5 ≤ w) (post : Program)
    (s : State) (m : ℕ →₀ ℕ)
    (hbits : ∀ a, 1 ≤ a → a ≤ 5 → m a ≤ 1)
    (hpc : s.pc = 12) (hh : s.halted = false) (hM : InputLoopRel m 0 s.mem)
    (hm : usedCells s.mem ≤ 3 * usedCells m + 18)
    (hp : s.peak ≤ w * (3 * usedCells m + 18)) :
    let t := (stepFn w noOracle (inputPrologue next ++ post))^[22] s
    t.pc = next ∧ t.halted = false ∧ t.time = s.time + 22 ∧
      InputReady m t.mem ∧ t.peak ≤ w * (3 * usedCells m + 18) := by
  have hcontrol := inputPrologue_finish_control w next hw post s hpc hh hM.2.2.1 hM.2.2.2.1
  have heffect := inputPrologue_finish_effect w next hw post s m hbits hpc hh hM
  have hmemall := inputPrologue_finish_mem_bounds w next post s
    (3 * usedCells m + 18) hpc hh hM.2.2.1 hM.2.2.2.1 hm (by omega)
  exact ⟨hcontrol.1, hcontrol.2.1, hcontrol.2.2, inputPrologue_decoded_ready m s.mem _ hM heffect,
    prologue_iterate_peak_le w _ s 22 _ hp hmemall⟩

/-- Appendix C.1.1: "Bounds hold on every execution."
The complete executable prologue interleaves the input, clears the other lanes,
and preserves a constant-space overhead even for sparse bit strings. -/
theorem inputPrologue_run (w next : ℕ) (hw : 5 ≤ w) (post : Program)
    (x : List Bool) :
    let n := 34 + 7 * (x.length - 5)
    let t := (stepFn w noOracle (inputPrologue next ++ post))^[n]
      (init w (loadInput x))
    t.pc = next ∧ t.halted = false ∧ t.time = n ∧
      InputReady (loadInput x) t.mem ∧
      t.peak ≤ w * (3 * usedCells (loadInput x) + 18) := by
  let f := stepFn w noOracle (inputPrologue next ++ post)
  let s := init w (loadInput x)
  let a := f^[12] s
  let b := f^[7 * (x.length - 5)] a
  obtain ⟨ha, hha, hta, hMa, hma, hpa⟩ := inputPrologue_initialize w next hw post x
  have hb := inputPrologue_loop_run w next post a (loadInput x) (x.length - 5)
    ha hha hMa hma hpa
  have hc := inputPrologue_finish w next hw post b (loadInput x)
    (fun i hi hi' => loadInput_positive_le_one x i hi) hb.1 hb.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2
  have he : f^[34 + 7 * (x.length - 5)] s = f^[22] b := by
    change f^[34 + 7 * (x.length - 5)] s =
      f^[22] (f^[7 * (x.length - 5)] (f^[12] s))
    rw [show 34 + 7 * (x.length - 5) = 22 + (7 * (x.length - 5) + 12) by omega]
    simp only [Function.iterate_add_apply]
  dsimp only
  change (f^[34 + 7 * (x.length - 5)] s).pc = _ ∧ _
  rw [he]
  refine ⟨hc.1, hc.2.1, ?_, hc.2.2.2⟩
  rw [hc.2.2.1, hb.2.2.1, hta]
  omega

end FasterSVP.GDD26.WordRAM.Compose
