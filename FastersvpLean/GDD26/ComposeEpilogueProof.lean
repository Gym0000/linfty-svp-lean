import FastersvpLean.GDD26.ComposeEpilogue
import FastersvpLean.GDD26.ComposePrologue
import FastersvpLean.GDD26.ComposeProgram
import FastersvpLean.GDD26.ComposeSim
import FastersvpLean.GDD26.ComposeBase

/-!
# GDD26: correctness of the executable output epilogue

## Modelling notes

Memory, word operations, natural addresses, and output reading are unchanged. The
copy loop runs upwards, after packing the first five logical words as Boolean
bits. Its space proof counts sparse memory by its highest nonzero address, rather
than charging the possibly much larger output length as allocated memory.
Appendix C.1.1 has no numbered operational copying lemma; theorem docstrings quote
its computational model without assigning an invented lemma number.
-/

noncomputable section
namespace FasterSVP.GDD26.WordRAM.Compose

/-- A code block occurs at an absolute address in an arbitrary surrounding program. -/
def EpilogueCodeAt (C : Program) (base : ℕ) : Prop :=
  ∀ j < 36, C[base + j]? = (outputEpilogue base)[j]?

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
Updating a low address preserves an address-range bound. -/
theorem epilogue_usedCells_update {m : ℕ →₀ ℕ} {B a v : ℕ}
    (hm : usedCells m ≤ B) (ha : a < B ∨ v = 0) :
    usedCells (m.update a v) ≤ B := by
  apply (usedCells_le_iff _ _).2
  intro b hb
  by_cases hba : b = a
  · subst b
    simp only [Finsupp.update_apply, ↓reduceIte] at hb
    rcases ha with ha | ha
    · exact ha
    · exact False.elim (hb ha)
  · rw [Finsupp.update_apply, if_neg hba] at hb
    exact (usedCells_le_iff _ _).1 hm b hb

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
A bound for the old peak and the next memory bounds the next peak. -/
theorem epilogue_step_peak (w : ℕ) (C : Program) (s : State) (B K : ℕ)
    (hs : s.peak ≤ K) (hm : usedCells (stepFn w noOracle C s).mem ≤ B)
    (hB : w * B ≤ K) : (stepFn w noOracle C s).peak ≤ K := by
  have hspace : spaceBits w (stepFn w noOracle C s).mem ≤ K :=
    (Nat.mul_le_mul_left w hm).trans hB
  cases hh : s.halted <;> simp only [stepFn, hh, Bool.false_eq_true, ↓reduceIte] at *
  · cases hi : C[s.pc]? with
    | none => exact hs
    | some i => cases i <;> simp_all [State.advance, spaceBits, max_le_iff]
  · exact hs

/-- Boolean normalization of a logical word. -/
def outputBit (m : ℕ →₀ ℕ) (i : ℕ) : ℕ := if m i = 0 then 0 else 1

/-- The five protected output bits, in their executable packing order. -/
def outputPrefixValue (m : ℕ →₀ ℕ) : ℕ :=
  16 * outputBit m 1 + 8 * outputBit m 2 + 4 * outputBit m 3 +
    2 * outputBit m 4 + outputBit m 5

/-- Appendix C.1.1: "Multiword arithmetic is charged."
Five normalized output words fit in a five-bit package. -/
theorem outputPrefixValue_lt (m : ℕ →₀ ℕ) : outputPrefixValue m < 32 := by
  have hb (i : ℕ) : outputBit m i ≤ 1 := by unfold outputBit; split <;> omega
  have := hb 1
  have := hb 2
  have := hb 3
  have := hb 4
  have := hb 5
  dsimp [outputPrefixValue]
  omega

/-- Appendix C.1.1: "Multiword arithmetic is charged."
Division and remainder recover each protected Boolean word exactly. -/
theorem outputPrefixValue_decode (m : ℕ →₀ ℕ) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 5) :
    outputPrefixValue m / 2 ^ (5 - i) % 2 = outputBit m i := by
  have hb (i : ℕ) : outputBit m i ≤ 1 := by unfold outputBit; split <;> omega
  have := hb 1
  have := hb 2
  have := hb 3
  have := hb 4
  have := hb 5
  interval_cases i <;> norm_num [outputPrefixValue] <;> omega

/-- An ordinary instruction with one low direct destination and no branch. -/
def EpilogueLowStraight (B : ℕ) : Instr → Prop
  | .const d _ | .add d _ _ | .addCarry d _ _ | .sub d _ _
  | .mul d _ _ | .mulHigh d _ _ | .div d _ _ | .mod d _ _
  | .lt d _ _ | .load d _ _ _ => d < B
  | _ => False

/-- Appendix C.1.1: "Time counts word operations."
"Space counts bits, including vectors, IDs, seeds, indices, code descriptions,
output, and temporary storage."
An ordinary low-register instruction respects a fixed memory and peak envelope. -/
theorem epilogue_low_step (w : ℕ) (C : Program) (s : State) (B K : ℕ) (i : Instr)
    (hh : s.halted = false) (hi : C[s.pc]? = some i) (hl : EpilogueLowStraight B i)
    (hm : usedCells s.mem ≤ B) (hp : s.peak ≤ K) (hK : w * B ≤ K) :
    (stepFn w noOracle C s).pc = s.pc + 1 ∧
    (stepFn w noOracle C s).halted = false ∧
    (stepFn w noOracle C s).time = s.time + 1 ∧
    usedCells (stepFn w noOracle C s).mem ≤ B ∧
    (stepFn w noOracle C s).peak ≤ K := by
  have hu (d v : ℕ) (hd : d < B) : usedCells (s.mem.update d v) ≤ B :=
    epilogue_usedCells_update hm (Or.inl hd)
  cases i <;> simp only [EpilogueLowStraight] at hl <;> try contradiction
  all_goals
    simp only [stepFn, hh, Bool.false_eq_true, ↓reduceIte, hi, Instr.exec, State.advance]
    refine ⟨True.intro, True.intro, True.intro, hu _ _ hl, max_le hp ?_⟩
    exact (Nat.mul_le_mul_left w (hu _ _ hl)).trans hK

/-- Appendix C.1.1: "Time counts word operations."
"Space counts bits, including vectors, IDs, seeds, indices, code descriptions,
output, and temporary storage."
A straight prefix of low-register instructions stays in the same memory and peak
envelope at every intermediate step. -/
theorem epilogue_low_prefix (w : ℕ) (C : Program) (s : State) (base n B K : ℕ)
    (hpc : s.pc = base) (hh : s.halted = false)
    (hm : usedCells s.mem ≤ B) (hp : s.peak ≤ K) (hK : w * B ≤ K)
    (hcode : ∀ j < n, ∃ i, C[base + j]? = some i ∧ EpilogueLowStraight B i) :
    let t := (stepFn w noOracle C)^[n] s
    t.pc = base + n ∧ t.halted = false ∧ t.time = s.time + n ∧
      usedCells t.mem ≤ B ∧ t.peak ≤ K := by
  induction n with
  | zero => simp_all
  | succ n ih =>
      obtain ⟨hnpc, hnh, hnt, hnm, hnp⟩ := ih (fun j hj => hcode j (by omega))
      obtain ⟨i, hi, hl⟩ := hcode n (by omega)
      have h := epilogue_low_step w C ((stepFn w noOracle C)^[n] s) B K i
        hnh (by simpa only [hnpc] using hi) hl hnm hnp hK
      simpa only [Function.iterate_succ_apply', hnpc, hnt, Nat.add_assoc] using h

/-- Appendix C.1.1: "Time counts word operations."
Three ordinary instructions append one normalized source word to a protected
bit package. The old package has at most four bits, so no addition overflows. -/
theorem outputEpilogue_pack_chunk (w : ℕ) (hw : 5 ≤ w) (C : Program) (s : State)
    (a : ℕ) (hh : s.halted = false) (hz : s.mem 5 = 0) (hp : s.mem 1 < 16)
    (h0 : C[s.pc]? = some (.lt 4 5 a))
    (h1 : C[s.pc + 1]? = some (.add 1 1 1))
    (h2 : C[s.pc + 2]? = some (.add 1 1 4)) :
    let b := if 0 < s.mem a then 1 else 0
    let t := (stepFn w noOracle C)^[3] s
    t.pc = s.pc + 3 ∧ t.halted = false ∧ t.time = s.time + 3 ∧
      t.mem 1 = 2 * s.mem 1 + b ∧
      ∀ j, j ≠ 1 → j ≠ 4 → t.mem j = s.mem j := by
  have hpow : 32 ≤ 2 ^ w := by
    calc 32 = 2 ^ 5 := by norm_num
         _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hb : (if 0 < s.mem a then 1 else 0) ≤ 1 := by split <;> omega
  have hm1 : (s.mem 1 + s.mem 1) % 2 ^ w = 2 * s.mem 1 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hm2 : (2 * s.mem 1 + (if 0 < s.mem a then 1 else 0)) % 2 ^ w =
      2 * s.mem 1 + (if 0 < s.mem a then 1 else 0) := Nat.mod_eq_of_lt (by omega)
  dsimp only
  simp [Function.iterate_succ_apply, stepFn, hh, State.advance, Instr.exec,
    Finsupp.update_apply, hz, h0, h1, h2, hm1, hm2, Nat.add_assoc]
  intro j hj1 hj4
  simp_all

/-- Appendix C.1.1: "Time counts word operations."
The first seventeen linked instructions normalize and pack the five protected
caller bits, while preserving all cells outside registers one, four, and five. -/
theorem outputEpilogue_pack_run (w base : ℕ) (hw : 5 ≤ w) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State) (m : ℕ →₀ ℕ)
    (hpc : s.pc = base) (hh : s.halted = false) (hc : LaneRel 0 m s.mem) :
    let t := (stepFn w noOracle C)^[17] s
    t.pc = base + 17 ∧ t.halted = false ∧ t.time = s.time + 17 ∧
      t.mem 1 = outputPrefixValue m ∧
      ∀ a, a ≠ 1 → a ≠ 4 → a ≠ 5 → t.mem a = s.mem a := by
  have hb (i : ℕ) : outputBit m i ≤ 1 := by unfold outputBit; split <;> omega
  have hb1 := hb 1
  have hb2 := hb 2
  have hb3 := hb 3
  have hb4 := hb 4
  have hbit (i : ℕ) : (if 0 < s.mem (3 * i) then 1 else 0) = outputBit m i := by
    have h := hc i
    simp only [laneAddr, Nat.add_zero] at h
    rw [h]
    simp only [outputBit]
    split_ifs <;> omega
  let f := stepFn w noOracle C
  let u0 := f^[2] s
  let u1 := f^[3] u0
  let u2 := f^[3] u1
  let u3 := f^[3] u2
  let u4 := f^[3] u3
  let u5 := f^[3] u4
  have hc0 := hcode 0 (by omega)
  have hc1 := hcode 1 (by omega)
  have hc2 := hcode 2 (by omega)
  have hc3 := hcode 3 (by omega)
  have hc4 := hcode 4 (by omega)
  have hc5 := hcode 5 (by omega)
  have hc6 := hcode 6 (by omega)
  have hc7 := hcode 7 (by omega)
  have hc8 := hcode 8 (by omega)
  have hc9 := hcode 9 (by omega)
  have hc10 := hcode 10 (by omega)
  have hc11 := hcode 11 (by omega)
  have hc12 := hcode 12 (by omega)
  have hc13 := hcode 13 (by omega)
  have hc14 := hcode 14 (by omega)
  have hc15 := hcode 15 (by omega)
  have hc16 := hcode 16 (by omega)
  norm_num [outputEpilogue, outputPack, outputDecode] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16
  have hboot : u0.pc = base + 2 ∧ u0.halted = false ∧ u0.time = s.time + 2 ∧
      u0.mem 1 = 0 ∧ u0.mem 5 = 0 ∧
      ∀ j, j ≠ 1 → j ≠ 5 → u0.mem j = s.mem j := by
    change ((stepFn w noOracle C)^[2] s).pc = base + 2 ∧
      ((stepFn w noOracle C)^[2] s).halted = false ∧
      ((stepFn w noOracle C)^[2] s).time = s.time + 2 ∧
      ((stepFn w noOracle C)^[2] s).mem 1 = 0 ∧
      ((stepFn w noOracle C)^[2] s).mem 5 = 0 ∧
      ∀ j, j ≠ 1 → j ≠ 5 → ((stepFn w noOracle C)^[2] s).mem j = s.mem j
    simp [Function.iterate_succ_apply, stepFn, hpc, hh, State.advance, Instr.exec,
      Finsupp.update_apply, hc0, hc1, Nat.add_assoc]
    all_goals intro j hj1 hj5; simp_all
  obtain ⟨hpc0, hh0, ht0, hv0, hz0, hoff0⟩ := hboot
  have hsource1 : u0.mem 3 = s.mem 3 := by
    exact hoff0 3 (by omega) (by omega)
  have hz1 : u0.mem 5 = 0 := by
    exact hz0
  obtain ⟨hpc1, hh1, ht1, hval1, hoff1⟩ := outputEpilogue_pack_chunk w hw C u0
    3 hh0 hz1 (by rw [hv0]; omega)
    (by simpa only [hpc0, Nat.add_assoc, Nat.reduceAdd] using hc2)
    (by simpa only [hpc0, Nat.add_assoc, Nat.reduceAdd] using hc3)
    (by simpa only [hpc0, Nat.add_assoc, Nat.reduceAdd] using hc4)
  change u1.pc = u0.pc + 3 at hpc1
  change u1.time = u0.time + 3 at ht1
  have hv1 : u1.mem 1 = 2 * (0) + outputBit m 1 := by
    rw [hval1, hv0, hsource1]
    have h := hbit 1
    norm_num at h
    rw [h]
  have hpc1' : u1.pc = base + 5 := by omega
  clear hpc1
  have hpc1 := hpc1'
  have hsource2 : u1.mem 6 = s.mem 6 := by
    rw [hoff1 6 (by omega) (by omega)]
    exact hoff0 6 (by omega) (by omega)
  have hz2 : u1.mem 5 = 0 := by
    rw [hoff1 5 (by omega) (by omega)]
    exact hz0
  obtain ⟨hpc2, hh2, ht2, hval2, hoff2⟩ := outputEpilogue_pack_chunk w hw C u1
    6 hh1 hz2 (by rw [hv1]; omega)
    (by simpa only [hpc1, Nat.add_assoc, Nat.reduceAdd] using hc5)
    (by simpa only [hpc1, Nat.add_assoc, Nat.reduceAdd] using hc6)
    (by simpa only [hpc1, Nat.add_assoc, Nat.reduceAdd] using hc7)
  change u2.pc = u1.pc + 3 at hpc2
  change u2.time = u1.time + 3 at ht2
  have hv2 : u2.mem 1 = 2 * (2 * (0) + outputBit m 1) + outputBit m 2 := by
    rw [hval2, hv1, hsource2]
    have h := hbit 2
    norm_num at h
    rw [h]
  have hpc2' : u2.pc = base + 8 := by omega
  clear hpc2
  have hpc2 := hpc2'
  have hsource3 : u2.mem 9 = s.mem 9 := by
    rw [hoff2 9 (by omega) (by omega)]
    rw [hoff1 9 (by omega) (by omega)]
    exact hoff0 9 (by omega) (by omega)
  have hz3 : u2.mem 5 = 0 := by
    rw [hoff2 5 (by omega) (by omega)]
    rw [hoff1 5 (by omega) (by omega)]
    exact hz0
  obtain ⟨hpc3, hh3, ht3, hval3, hoff3⟩ := outputEpilogue_pack_chunk w hw C u2
    9 hh2 hz3 (by rw [hv2]; omega)
    (by simpa only [hpc2, Nat.add_assoc, Nat.reduceAdd] using hc8)
    (by simpa only [hpc2, Nat.add_assoc, Nat.reduceAdd] using hc9)
    (by simpa only [hpc2, Nat.add_assoc, Nat.reduceAdd] using hc10)
  change u3.pc = u2.pc + 3 at hpc3
  change u3.time = u2.time + 3 at ht3
  have hv3 : u3.mem 1 = 2 * (2 * (2 * (0) + outputBit m 1) + outputBit m 2) + outputBit m 3 := by
    rw [hval3, hv2, hsource3]
    have h := hbit 3
    norm_num at h
    rw [h]
  have hpc3' : u3.pc = base + 11 := by omega
  clear hpc3
  have hpc3 := hpc3'
  have hsource4 : u3.mem 12 = s.mem 12 := by
    rw [hoff3 12 (by omega) (by omega)]
    rw [hoff2 12 (by omega) (by omega)]
    rw [hoff1 12 (by omega) (by omega)]
    exact hoff0 12 (by omega) (by omega)
  have hz4 : u3.mem 5 = 0 := by
    rw [hoff3 5 (by omega) (by omega)]
    rw [hoff2 5 (by omega) (by omega)]
    rw [hoff1 5 (by omega) (by omega)]
    exact hz0
  obtain ⟨hpc4, hh4, ht4, hval4, hoff4⟩ := outputEpilogue_pack_chunk w hw C u3
    12 hh3 hz4 (by rw [hv3]; omega)
    (by simpa only [hpc3, Nat.add_assoc, Nat.reduceAdd] using hc11)
    (by simpa only [hpc3, Nat.add_assoc, Nat.reduceAdd] using hc12)
    (by simpa only [hpc3, Nat.add_assoc, Nat.reduceAdd] using hc13)
  change u4.pc = u3.pc + 3 at hpc4
  change u4.time = u3.time + 3 at ht4
  have hv4 : u4.mem 1 = 2 * (2 * (2 * (2 * (0) + outputBit m 1) + outputBit m 2) + outputBit m 3) + outputBit m 4 := by
    rw [hval4, hv3, hsource4]
    have h := hbit 4
    norm_num at h
    rw [h]
  have hpc4' : u4.pc = base + 14 := by omega
  clear hpc4
  have hpc4 := hpc4'
  have hsource5 : u4.mem 15 = s.mem 15 := by
    rw [hoff4 15 (by omega) (by omega)]
    rw [hoff3 15 (by omega) (by omega)]
    rw [hoff2 15 (by omega) (by omega)]
    rw [hoff1 15 (by omega) (by omega)]
    exact hoff0 15 (by omega) (by omega)
  have hz5 : u4.mem 5 = 0 := by
    rw [hoff4 5 (by omega) (by omega)]
    rw [hoff3 5 (by omega) (by omega)]
    rw [hoff2 5 (by omega) (by omega)]
    rw [hoff1 5 (by omega) (by omega)]
    exact hz0
  obtain ⟨hpc5, hh5, ht5, hval5, hoff5⟩ := outputEpilogue_pack_chunk w hw C u4
    15 hh4 hz5 (by rw [hv4]; omega)
    (by simpa only [hpc4, Nat.add_assoc, Nat.reduceAdd] using hc14)
    (by simpa only [hpc4, Nat.add_assoc, Nat.reduceAdd] using hc15)
    (by simpa only [hpc4, Nat.add_assoc, Nat.reduceAdd] using hc16)
  change u5.pc = u4.pc + 3 at hpc5
  change u5.time = u4.time + 3 at ht5
  have hv5 : u5.mem 1 = 2 * (2 * (2 * (2 * (2 * (0) + outputBit m 1) + outputBit m 2) + outputBit m 3) + outputBit m 4) + outputBit m 5 := by
    rw [hval5, hv4, hsource5]
    have h := hbit 5
    norm_num at h
    rw [h]
  have hpc5' : u5.pc = base + 17 := by omega
  clear hpc5
  have hpc5 := hpc5'
  have he : f^[17] s = u5 := by
    change f^[17] s = f^[3] (f^[3] (f^[3] (f^[3] (f^[3] (f^[2] s)))))
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    all_goals rfl
  change (f^[17] s).pc = _ ∧ _
  rw [he]
  refine ⟨hpc5, hh5, ?_, ?_, ?_⟩
  · omega
  · rw [hv5]
    dsimp only [outputPrefixValue]
    omega
  · intro j hj1 hj4 hj5
    rw [hoff5 j hj1 hj4, hoff4 j hj1 hj4, hoff3 j hj1 hj4,
      hoff2 j hj1 hj4, hoff1 j hj1 hj4, hoff0 j hj1 hj5]

/-- Appendix C.1.1: "Time counts word operations."
One successful upward copy iteration executes six instructions. The source lies
strictly above all written output cells and above the low scratch registers. -/
theorem outputEpilogue_loop_body (w base : ℕ) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State)
    (hpc : s.pc = base + 19) (hh : s.halted = false)
    (hone : s.mem 5 = 1) (hi : 5 ≤ s.mem 2) (hmore : s.mem 2 < s.mem 0)
    (hword : s.mem 0 < 2 ^ w) :
    let i := s.mem 2
    let v := s.mem (3 * (i + 1))
    let t := (stepFn w noOracle C)^[6] s
    t.pc = base + 19 ∧ t.halted = false ∧ t.time = s.time + 6 ∧
      t.mem = (((s.mem.update 4 1).update 2 (i + 1)).update 4 v).update (i + 1) v := by
  have hc19 := hcode 19 (by omega)
  have hc20 := hcode 20 (by omega)
  have hc22 := hcode 22 (by omega)
  have hc23 := hcode 23 (by omega)
  have hc24 := hcode 24 (by omega)
  have hc25 := hcode 25 (by omega)
  norm_num [outputEpilogue, outputPack, outputDecode] at hc19 hc20 hc22 hc23 hc24 hc25
  have hmod : (s.mem 2 + 1) % 2 ^ w = s.mem 2 + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hi4 : s.mem 2 ≠ 4 := by omega
  have hn2 : s.mem 2 + 1 ≠ 2 := by omega
  have hn4 : s.mem 2 + 1 ≠ 4 := by omega
  have hn5 : s.mem 2 + 1 ≠ 5 := by omega
  have hs2 : 3 * (s.mem 2 + 1) ≠ 2 := by omega
  have hs4 : 3 * (s.mem 2 + 1) ≠ 4 := by omega
  have hs5 : 3 * (s.mem 2 + 1) ≠ 5 := by omega
  dsimp only
  simp (disch := omega) [Function.iterate_succ_apply, stepFn, hpc, hh,
    State.advance, Instr.exec, Finsupp.update_apply, Nat.add_assoc,
    hc19, hc20, hc22, hc23, hc24, hc25, hone, hmore, hmod, hi4, hn2, hn4, hn5, hs2, hs4, hs5, Ne.symm hn2, Ne.symm hn4, Ne.symm hn5]
  all_goals
    ext a
    simp only [Finsupp.update_apply]
    split_ifs <;> simp_all

/-- Appendix C.1.1: "Time counts word operations."
The failed loop test reaches the final decoder after three ordinary instructions,
preserving every cell except the condition register. -/
theorem outputEpilogue_loop_exit (w base : ℕ) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State)
    (hpc : s.pc = base + 19) (hh : s.halted = false)
    (hone : s.mem 5 = 1) (hstop : s.mem 0 ≤ s.mem 2) :
    let t := (stepFn w noOracle C)^[3] s
    t.pc = base + 26 ∧ t.halted = false ∧ t.time = s.time + 3 ∧
      t.mem = s.mem.update 4 0 := by
  have hc19 := hcode 19 (by omega)
  have hc20 := hcode 20 (by omega)
  have hc21 := hcode 21 (by omega)
  norm_num [outputEpilogue, outputPack, outputDecode] at hc19 hc20 hc21
  dsimp only
  simp [Function.iterate_succ_apply, stepFn, hpc, hh,
    State.advance, Instr.exec, Finsupp.update_apply, Nat.add_assoc,
    hc19, hc20, hc21, hone, Nat.not_lt.mpr hstop]

/-- Appendix C.1.1: "Time counts word operations."
The final ten linked instructions decode all five protected Boolean bits and halt,
leaving the output header and the higher output cells unchanged. -/
theorem outputEpilogue_decode_run (w base : ℕ) (hw : 5 ≤ w) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State)
    (hpc : s.pc = base + 26) (hh : s.halted = false) (hpack : s.mem 1 < 32) :
    let t := (stepFn w noOracle C)^[10] s
    t.pc = base + 35 ∧ t.halted = true ∧ t.time = s.time + 10 ∧
      t.mem 1 = s.mem 1 / 16 ∧ t.mem 2 = s.mem 1 / 8 % 2 ∧
      t.mem 3 = s.mem 1 / 4 % 2 ∧ t.mem 4 = s.mem 1 / 2 % 2 ∧
      t.mem 5 = s.mem 1 % 2 ∧
      ∀ a, a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 5 → t.mem a = s.mem a := by
  have htwo : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt (by
    have hpow : 32 ≤ 2 ^ w := by
      calc 32 = 2 ^ 5 := by norm_num
           _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    omega)
  have htop : (if s.mem 1 / 8 % 2 < s.mem 1 / 8 then 1 else 0) = s.mem 1 / 16 := by
    split <;> omega
  have hc26 := hcode 26 (by omega)
  have hc27 := hcode 27 (by omega)
  have hc28 := hcode 28 (by omega)
  have hc29 := hcode 29 (by omega)
  have hc30 := hcode 30 (by omega)
  have hc31 := hcode 31 (by omega)
  have hc32 := hcode 32 (by omega)
  have hc33 := hcode 33 (by omega)
  have hc34 := hcode 34 (by omega)
  have hc35 := hcode 35 (by omega)
  norm_num [outputEpilogue, outputPack, outputDecode] at hc26 hc27 hc28 hc29 hc30 hc31 hc32 hc33 hc34 hc35
  dsimp only
  simp [Function.iterate_succ_apply, stepFn, hpc, hh,
    State.advance, Instr.exec, Finsupp.update_apply, Nat.add_assoc,
    htwo, Nat.div_div_eq_div_mul, htop,
hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35]
  intro a h1 h2 h3 h4 h5
  simp_all

/-- Functional invariant of the ascending output copy loop. -/
structure OutputLoopInv (m : ℕ →₀ ℕ) (s : State) (i : ℕ) : Prop where
  index : s.mem 2 = i
  one : s.mem 5 = 1
  packed : s.mem 1 = outputPrefixValue m
  header : s.mem 0 = m 0
  copied : ∀ j, 6 ≤ j → j ≤ i → s.mem j = m j
  future : ∀ j, i < j → s.mem (3 * j) = m j

/-- Appendix C.1.1: "Bounds hold on every execution."
Ascending copying preserves all later caller sources and all earlier output cells. -/
theorem outputEpilogue_loop_invariant (w base : ℕ) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State) (m : ℕ →₀ ℕ) (i : ℕ)
    (hpc : s.pc = base + 19) (hh : s.halted = false)
    (hinv : OutputLoopInv m s i) (hi : 5 ≤ i) (hmore : i < m 0)
    (hword : m 0 < 2 ^ w) :
    let t := (stepFn w noOracle C)^[6] s
    t.pc = base + 19 ∧ t.halted = false ∧ t.time = s.time + 6 ∧
      OutputLoopInv m t (i + 1) := by
  obtain ⟨hpc', hh', ht, he⟩ := outputEpilogue_loop_body w base C hcode s hpc hh
    hinv.one (by simpa only [hinv.index] using hi)
    (by simpa only [hinv.index, hinv.header] using hmore)
    (by simpa only [hinv.header] using hword)
  rw [hinv.index, hinv.future _ (by omega)] at he
  refine ⟨hpc', hh', ht, ?_⟩
  constructor
  · rw [he]
    simp [Finsupp.update_apply, show (2 : ℕ) ≠ i + 1 by omega]
  · rw [he]
    simp [Finsupp.update_apply, show (5 : ℕ) ≠ i + 1 by omega, hinv.one]
  · rw [he]
    simp [Finsupp.update_apply, show (1 : ℕ) ≠ i + 1 by omega, hinv.packed]
    all_goals omega
  · rw [he]
    simp [Finsupp.update_apply, show (0 : ℕ) ≠ i + 1 by omega, hinv.header]
  · intro j hj hji
    rw [he]
    by_cases hj' : j = i + 1
    · subst j
      simp [Finsupp.update_apply]
    · simp [Finsupp.update_apply, hj', show j ≠ 4 by omega, show j ≠ 2 by omega,
        hinv.copied j hj (by omega)]
  · intro j hj
    rw [he]
    simp [Finsupp.update_apply, show 3 * j ≠ i + 1 by omega,
      show 3 * j ≠ 4 by omega, show 3 * j ≠ 2 by omega,
      hinv.future j (by omega)]

/-- Appendix C.1.1: "Time counts word operations."
Any finite prefix of the ascending loop copies exactly its prescribed output cells
in six instructions per bit. -/
theorem outputEpilogue_loop_iterations (w base : ℕ) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State) (m : ℕ →₀ ℕ)
    (hpc : s.pc = base + 19) (hh : s.halted = false)
    (hinv : OutputLoopInv m s 5) (hword : m 0 < 2 ^ w)
    (n : ℕ) (hn : n ≤ m 0 - 5) :
    let t := (stepFn w noOracle C)^[6 * n] s
    t.pc = base + 19 ∧ t.halted = false ∧ t.time = s.time + 6 * n ∧
      OutputLoopInv m t (5 + n) := by
  induction n with
  | zero => simpa only [Nat.mul_zero, Function.iterate_zero_apply, Nat.add_zero] using
      (show s.pc = base + 19 ∧ s.halted = false ∧ s.time = s.time ∧ OutputLoopInv m s 5 from
        ⟨hpc, hh, rfl, hinv⟩)
  | succ n ih =>
      obtain ⟨hpc', hh', ht, hr⟩ := ih (by omega)
      have h := outputEpilogue_loop_invariant w base C hcode
        ((stepFn w noOracle C)^[6 * n] s) m (5 + n) hpc' hh' hr (by omega)
        (by omega) hword
      have he : 6 * (n + 1) = 6 + 6 * n := by omega
      simpa only [he, Function.iterate_add_apply, ht, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using h

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
Bounding every intermediate memory image bounds the peak counter of a finite run. -/
theorem epilogue_prefix_peak (w : ℕ) (C : Program) (s : State) (n B K : ℕ)
    (hp : s.peak ≤ K) (hK : w * B ≤ K)
    (hm : ∀ j ≤ n, usedCells ((stepFn w noOracle C)^[j] s).mem ≤ B) :
    ((stepFn w noOracle C)^[n] s).peak ≤ K := by
  induction n with
  | zero => exact hp
  | succ n ih =>
      have hp' := ih (fun j hj => hm j (by omega))
      rw [Function.iterate_succ_apply']
      exact epilogue_step_peak w C _ B K hp'
        (by simpa only [Function.iterate_succ_apply'] using hm (n + 1) le_rfl) hK

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
One ascending loop iteration respects the old address range and the low-register
space allowance, including every intermediate memory image. -/
theorem outputEpilogue_loop_body_bounds (w base : ℕ) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State) (B K : ℕ)
    (hpc : s.pc = base + 19) (hh : s.halted = false)
    (hone : s.mem 5 = 1) (hi : 5 ≤ s.mem 2) (hmore : s.mem 2 < s.mem 0)
    (hword : s.mem 0 < 2 ^ w) (hB : 6 ≤ B)
    (hm : usedCells s.mem ≤ B) (hp : s.peak ≤ K) (hK : w * B ≤ K) :
    let t := (stepFn w noOracle C)^[6] s
    usedCells t.mem ≤ B ∧ t.peak ≤ K := by
  have hc19 := hcode 19 (by omega)
  have hc20 := hcode 20 (by omega)
  have hc22 := hcode 22 (by omega)
  have hc23 := hcode 23 (by omega)
  have hc24 := hcode 24 (by omega)
  have hc25 := hcode 25 (by omega)
  norm_num [outputEpilogue, outputPack, outputDecode] at hc19 hc20 hc22 hc23 hc24 hc25
  have hmod : (s.mem 2 + 1) % 2 ^ w = s.mem 2 + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hi4 : s.mem 2 ≠ 4 := by omega
  have hn2 : s.mem 2 + 1 ≠ 2 := by omega
  have hn4 : s.mem 2 + 1 ≠ 4 := by omega
  have hn5 : s.mem 2 + 1 ≠ 5 := by omega
  have hs2 : 3 * (s.mem 2 + 1) ≠ 2 := by omega
  have hs4 : 3 * (s.mem 2 + 1) ≠ 4 := by omega
  have hs5 : 3 * (s.mem 2 + 1) ≠ 5 := by omega
  let v := s.mem (3 * (s.mem 2 + 1))
  have hu1 := epilogue_usedCells_update (a := 4) (v := 1) hm (Or.inl (by omega))
  have hu3 := epilogue_usedCells_update (a := 2) (v := s.mem 2 + 1)
    hu1 (Or.inl (by omega))
  have hu4 := epilogue_usedCells_update (a := 4) (v := v) hu3 (Or.inl (by omega))
  have hav : s.mem 2 + 1 < B ∨ v = 0 := by
    by_cases hv : v = 0
    · exact Or.inr hv
    · have hs := (usedCells_le_iff _ _).1 hm (3 * (s.mem 2 + 1)) hv
      exact Or.inl (by omega)
  have hu5 := epilogue_usedCells_update (a := s.mem 2 + 1) (v := v) hu4 hav
  have hmem : ∀ j ≤ 6, usedCells ((stepFn w noOracle C)^[j] s).mem ≤ B := by
    intro j hj
    interval_cases j <;>
      simp (disch := omega) [Function.iterate_succ_apply, Function.iterate_zero,
        id_eq, stepFn, hpc, hh, Bool.false_eq_true, ↓reduceIte,
        State.advance, Instr.exec, Finsupp.update_apply, Nat.add_assoc,
        Nat.reduceAdd, Nat.reduceMul, hc19, hc20, hc22, hc23, hc24, hc25,
        hone, hmore, hmod, hi4, hn2, hn4, hn5, hs2, hs4, hs5, Ne.symm hn2, Ne.symm hn4, Ne.symm hn5,
        Nat.one_ne_zero, ne_self_iff_false]
    all_goals first | exact hm | exact hu1 | exact hu3 | exact hu4 | exact hu5
  exact ⟨hmem 6 le_rfl, epilogue_prefix_peak w C s 6 B K hp hK hmem⟩

/-- Appendix C.1.1: "Time counts word operations."
The packing, initialization, and decoding regions use only low direct destinations. -/
theorem outputEpilogue_low_instruction (base B j : ℕ) (hB : 6 ≤ B)
    (hj : j < 36) (hpos : j < 19 ∨ 26 ≤ j ∧ j < 35) :
    ∃ i, (outputEpilogue base)[j]? = some i ∧ EpilogueLowStraight B i := by
  interval_cases j <;>
    simp_all [outputEpilogue, outputPack, outputDecode, EpilogueLowStraight] <;> omega

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
The straight low-register regions of the epilogue respect any enclosing memory
and peak bounds. -/
theorem outputEpilogue_low_bounds (w base start n B K : ℕ) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State)
    (hpc : s.pc = base + start) (hh : s.halted = false) (hB : 6 ≤ B)
    (hm : usedCells s.mem ≤ B) (hp : s.peak ≤ K) (hK : w * B ≤ K)
    (hpos : ∀ j < n, start + j < 19 ∨ 26 ≤ start + j ∧ start + j < 35) :
    let t := (stepFn w noOracle C)^[n] s
    t.pc = base + start + n ∧ t.halted = false ∧ t.time = s.time + n ∧
      usedCells t.mem ≤ B ∧ t.peak ≤ K := by
  apply epilogue_low_prefix w C s (base + start) n B K hpc hh hm hp hK
  intro j hj
  have hpos' := hpos j hj
  have hj' : start + j < 36 := by omega
  obtain ⟨i, hi, hl⟩ := outputEpilogue_low_instruction base B (start + j) hB hj' hpos'
  exact ⟨i, by simpa only [Nat.add_assoc] using (hcode _ hj').trans hi, hl⟩

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
The final failed loop test preserves the memory and peak envelopes. -/
theorem outputEpilogue_exit_bounds (w base : ℕ) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State) (B K : ℕ)
    (hpc : s.pc = base + 19) (hh : s.halted = false)
    (hone : s.mem 5 = 1) (hstop : s.mem 0 ≤ s.mem 2)
    (hB : 6 ≤ B) (hm : usedCells s.mem ≤ B) (hp : s.peak ≤ K) (hK : w * B ≤ K) :
    let t := (stepFn w noOracle C)^[3] s
    usedCells t.mem ≤ B ∧ t.peak ≤ K := by
  have hc19 := hcode 19 (by omega)
  have hc20 := hcode 20 (by omega)
  have hc21 := hcode 21 (by omega)
  norm_num [outputEpilogue, outputPack, outputDecode] at hc19 hc20 hc21
  have hu := epilogue_usedCells_update (a := 4) (v := 0) hm (Or.inl (by omega))
  have hmem : ∀ j ≤ 3, usedCells ((stepFn w noOracle C)^[j] s).mem ≤ B := by
    intro j hj
    interval_cases j <;>
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
        stepFn, hpc, hh, Bool.false_eq_true, ↓reduceIte,
        State.advance, Instr.exec, Finsupp.update_apply, Nat.add_assoc,
        Nat.reduceAdd, hc19, hc20, hc21, hone, Nat.not_lt.mpr hstop,
        Nat.one_ne_zero, Nat.zero_ne_one, ne_self_iff_false]
    all_goals first | exact hm | exact hu
  exact ⟨hmem 3 le_rfl, epilogue_prefix_peak w C s 3 B K hp hK hmem⟩

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
The decoder, including its final halt, preserves the memory and peak envelopes. -/
theorem outputEpilogue_decode_bounds (w base : ℕ) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State) (B K : ℕ)
    (hpc : s.pc = base + 26) (hh : s.halted = false)
    (hB : 6 ≤ B) (hm : usedCells s.mem ≤ B) (hp : s.peak ≤ K) (hK : w * B ≤ K) :
    let t := (stepFn w noOracle C)^[10] s
    usedCells t.mem ≤ B ∧ t.peak ≤ K := by
  obtain ⟨hpc', hh', _, hm', hp'⟩ := outputEpilogue_low_bounds w base 26 9 B K C
    hcode s hpc hh hB hm hp hK (by intro j hj; omega)
  have hc35 := hcode 35 (by omega)
  norm_num [outputEpilogue, outputPack, outputDecode] at hc35
  have he : (stepFn w noOracle C)^[10] s =
      stepFn w noOracle C ((stepFn w noOracle C)^[9] s) := by
    rw [show 10 = 9 + 1 by rfl, Function.iterate_succ_apply']
  have hi : C[((stepFn w noOracle C)^[9] s).pc]? = some .halt := by
    simpa only [hpc', Nat.add_assoc, Nat.reduceAdd] using hc35
  rw [he]
  have hm'' : usedCells (stepFn w noOracle C ((stepFn w noOracle C)^[9] s)).mem ≤ B := by
    simpa only [stepFn, hh', Bool.false_eq_true, ↓reduceIte, hi, State.advance] using hm'
  exact ⟨hm'', epilogue_step_peak w C _ B K hp' hm'' hK⟩

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
Every finite prefix of the output loop respects the same peak-space envelope. -/
theorem outputEpilogue_iterations_bounds (w base : ℕ) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State) (m : ℕ →₀ ℕ) (B K : ℕ)
    (hpc : s.pc = base + 19) (hh : s.halted = false)
    (hinv : OutputLoopInv m s 5) (hword : m 0 < 2 ^ w)
    (hB : 6 ≤ B) (hm : usedCells s.mem ≤ B) (hp : s.peak ≤ K) (hK : w * B ≤ K)
    (n : ℕ) (hn : n ≤ m 0 - 5) :
    let t := (stepFn w noOracle C)^[6 * n] s
    usedCells t.mem ≤ B ∧ t.peak ≤ K := by
  induction n with
  | zero => exact ⟨hm, hp⟩
  | succ n ih =>
      obtain ⟨hm', hp'⟩ := ih (by omega)
      obtain ⟨hpc', hh', _, hr⟩ := outputEpilogue_loop_iterations w base C hcode
        s m hpc hh hinv hword n (by omega)
      have h := outputEpilogue_loop_body_bounds w base C hcode
        ((stepFn w noOracle C)^[6 * n] s) B K hpc' hh' hr.one
        (by simpa only [hr.index] using (show 5 ≤ 5 + n by omega))
        (by simpa only [hr.index, hr.header] using (show 5 + n < m 0 by omega))
        (by simpa only [hr.header] using hword) hB hm' hp' hK
      have he : 6 * (n + 1) = 6 + 6 * n := by omega
      simpa only [he, Function.iterate_add_apply] using h

/-- Appendix C.1.1: "Time counts word operations."
Two instructions initialize the upward-loop index and its permanent one. -/
theorem outputEpilogue_initialize (w base : ℕ) (hw : 5 ≤ w) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State)
    (hpc : s.pc = base + 17) (hh : s.halted = false) :
    let t := (stepFn w noOracle C)^[2] s
    t.pc = base + 19 ∧ t.halted = false ∧ t.time = s.time + 2 ∧
      t.mem = (s.mem.update 2 5).update 5 1 := by
  have hpow : 32 ≤ 2 ^ w := by
    calc 32 = 2 ^ 5 := by norm_num
         _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hc17 := hcode 17 (by omega)
  have hc18 := hcode 18 (by omega)
  norm_num [outputEpilogue, outputPack, outputDecode] at hc17 hc18
  dsimp only
  simp [Function.iterate_succ_apply, stepFn, hpc, hh, State.advance, Instr.exec,
    Nat.add_assoc, hc17, hc18, Nat.mod_eq_of_lt (show 5 < 2 ^ w by omega),
    Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega)]

/-- Appendix C.1.1: "Time counts word operations."
"Bounds hold on every execution."
The executable linked epilogue halts with exactly the caller's Boolean output.
Its fuel is linear in the output length, and its peak includes all low scratch
registers and every intermediate copy image. -/
theorem outputEpilogue_run (w base : ℕ) (hw : 5 ≤ w) (C : Program)
    (hcode : EpilogueCodeAt C base) (s : State) (m : ℕ →₀ ℕ) (B K : ℕ)
    (hpc : s.pc = base) (hh : s.halted = false) (hc : LaneRel 0 m s.mem)
    (hword : m 0 < 2 ^ w) (hB : 6 ≤ B)
    (hm : usedCells s.mem ≤ B) (hp : s.peak ≤ K) (hK : w * B ≤ K) :
    ∃ n : ℕ, n ≤ 32 + 6 * m 0 ∧
      ((stepFn w noOracle C)^[n] s).halted = true ∧
      readOutput ((stepFn w noOracle C)^[n] s).mem = readOutput m ∧
      ((stepFn w noOracle C)^[n] s).peak ≤ K := by
  let f := stepFn w noOracle C
  let u := f^[17] s
  let v := f^[2] u
  let d := m 0 - 5
  let a := f^[6 * d] v
  let b := f^[3] a
  let t := f^[10] b
  obtain ⟨hupc, huh, hut, hupack, huoff⟩ :=
    outputEpilogue_pack_run w base hw C hcode s m hpc hh hc
  obtain ⟨_, _, _, hum, hup⟩ := outputEpilogue_low_bounds w base 0 17 B K C hcode s
    (by simpa using hpc) hh hB hm hp hK (by intro j hj; omega)
  obtain ⟨hvpc, hvh, hvt, hvmem⟩ :=
    outputEpilogue_initialize w base hw C hcode u hupc huh
  obtain ⟨_, _, _, hvm, hvp⟩ := outputEpilogue_low_bounds w base 17 2 B K C hcode u
    hupc huh hB hum hup hK (by intro j hj; omega)
  have hvi : OutputLoopInv m v 5 := by
    constructor
    · change ((stepFn w noOracle C)^[2] u).mem 2 = 5
      rw [hvmem]
      simp
    · change ((stepFn w noOracle C)^[2] u).mem 5 = 1
      rw [hvmem]
      simp
    · change ((stepFn w noOracle C)^[2] u).mem 1 = outputPrefixValue m
      rw [hvmem]
      simp only [Finsupp.update_apply, show (1 : ℕ) ≠ 5 by omega, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte]
      exact hupack
    · change ((stepFn w noOracle C)^[2] u).mem 0 = m 0
      rw [hvmem]
      simp only [Finsupp.update_apply, show (0 : ℕ) ≠ 5 by omega, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte]
      rw [huoff 0 (by omega) (by omega) (by omega)]
      simpa only [laneAddr, Nat.mul_zero, Nat.add_zero] using hc 0
    · intro j hj hj'
      omega
    · intro j hj
      have hsource : u.mem (3 * j) = s.mem (3 * j) :=
        huoff _ (by omega) (by omega) (by omega)
      change ((stepFn w noOracle C)^[2] u).mem (3 * j) = m j
      rw [hvmem]
      simp only [Finsupp.update_apply, if_neg (show 3 * j ≠ 5 by omega),
        if_neg (show 3 * j ≠ 2 by omega)]
      rw [hsource]
      simpa only [laneAddr, Nat.add_zero] using hc j
  obtain ⟨hapc, hah, hat, hai⟩ := outputEpilogue_loop_iterations w base C hcode
    v m hvpc hvh hvi hword d le_rfl
  obtain ⟨ham, hap⟩ := outputEpilogue_iterations_bounds w base C hcode
    v m B K hvpc hvh hvi hword hB hvm hvp hK d le_rfl
  have hstop : a.mem 0 ≤ a.mem 2 := by rw [hai.header, hai.index]; dsimp [d]; omega
  obtain ⟨hbpc, hbh, hbt, hbmem⟩ :=
    outputEpilogue_loop_exit w base C hcode a hapc hah hai.one hstop
  obtain ⟨hbm, hbp⟩ := outputEpilogue_exit_bounds w base C hcode a B K hapc hah
    hai.one hstop hB ham hap hK
  have hbpack : b.mem 1 = outputPrefixValue m := by
    change ((stepFn w noOracle C)^[3] a).mem 1 = outputPrefixValue m
    rw [hbmem]
    simpa using hai.packed
  obtain ⟨htpc, hth, htt, ht1, ht2, ht3, ht4, ht5, htoff⟩ :=
    outputEpilogue_decode_run w base hw C hcode b hbpc hbh
      (by rw [hbpack]; exact outputPrefixValue_lt m)
  obtain ⟨_, htp⟩ := outputEpilogue_decode_bounds w base C hcode b B K hbpc hbh
    hB hbm hbp hK
  have ht0 : t.mem 0 = m 0 := by
    rw [htoff 0 (by omega) (by omega) (by omega) (by omega) (by omega), hbmem]
    simpa using hai.header
  have htlow (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 5) : t.mem j = outputBit m j := by
    have hd := outputPrefixValue_decode m j hj hj'
    interval_cases j
    · rw [ht1, hbpack]
      norm_num at hd
      have hbound := outputPrefixValue_lt m
      omega
    · rw [ht2, hbpack]
      simpa using hd
    · rw [ht3, hbpack]
      simpa using hd
    · rw [ht4, hbpack]
      simpa using hd
    · rw [ht5, hbpack]
      simpa using hd
  have hthigh (j : ℕ) (hj : 6 ≤ j) (hj' : j ≤ m 0) : t.mem j = m j := by
    rw [htoff j (by omega) (by omega) (by omega) (by omega) (by omega), hbmem]
    simpa only [Finsupp.update_apply, if_neg (show j ≠ 4 by omega)] using
      hai.copied j hj (by dsimp [d]; omega)
  have hout : readOutput t.mem = readOutput m := by
    apply List.ext_getElem
    · simp [readOutput, ht0]
    · intro i hi hi'
      have hi0 : i < m 0 := by simpa [readOutput] using hi'
      simp only [readOutput, List.getElem_map, List.getElem_range]
      by_cases hlo : 1 + i ≤ 5
      · rw [htlow (1 + i) (by omega) hlo]
        simp only [outputBit]
        split_ifs <;> simp_all
      · rw [hthigh (1 + i) (by omega) (by omega)]
  have he : f^[32 + 6 * d] s = t := by
    change f^[32 + 6 * d] s = f^[10] (f^[3] (f^[6 * d] (f^[2] (f^[17] s))))
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    congr 1
    omega
  refine ⟨32 + 6 * d, by dsimp [d]; omega, ?_, ?_, ?_⟩
  · change (f^[32 + 6 * d] s).halted = true
    rw [he]
    exact hth
  · change readOutput (f^[32 + 6 * d] s).mem = readOutput m
    rw [he]
    exact hout
  · change (f^[32 + 6 * d] s).peak ≤ K
    rw [he]
    exact htp

end FasterSVP.GDD26.WordRAM.Compose
