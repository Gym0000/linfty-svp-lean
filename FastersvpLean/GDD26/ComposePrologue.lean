import FastersvpLean.GDD26.ComposeBase

/-!
# GDD26: scratch-safe input bootstrap

## Modelling notes

This module keeps the natural-address RAM and its bit-string input convention unchanged.
Before a prologue may use low cells for scratch, their original input bits must be saved.
The eight concrete additions below pack the five original bits in cells 1 through 5 into
cell 1. With `5 ≤ w`, every intermediate value fits in a word. This frees cells 2 through 5
without writing any high temporary address: sparse inputs therefore do not cause a large
space increase merely because their length header is large. The complete executable prologue
is also defined; its whole-loop simulation remains a separate compiler obligation.
Appendix C.1.1 has no numbered lemma
for this operational fact, so theorem docstrings quote the model rather than invent a number.
-/

noncomputable section
namespace FasterSVP.GDD26.WordRAM.Compose

/-- Pack the five initial low input bits into cell 1 before allocating low scratch cells. -/
def packInputPrefix : Program :=
  [.add 1 1 1, .add 1 1 2,
   .add 1 1 1, .add 1 1 3,
   .add 1 1 1, .add 1 1 4,
   .add 1 1 1, .add 1 1 5]

/-- The exact package, with original cell 1 in the most significant position. -/
def inputPrefixValue (m : ℕ →₀ ℕ) : ℕ :=
  16 * m 1 + 8 * m 2 + 4 * m 3 + 2 * m 4 + m 5

/-- Appendix C.1.1: "Multiword arithmetic is charged."
Five original bits fit into one word once its size is at least five. -/
theorem inputPrefixValue_lt {w : ℕ} (hw : 5 ≤ w) (m : ℕ →₀ ℕ)
    (hm : ∀ i, 1 ≤ i → i ≤ 5 → m i ≤ 1) : inputPrefixValue m < 2 ^ w := by
  have hpow : 32 ≤ 2 ^ w := by
    calc 32 = 2 ^ 5 := by norm_num
         _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have h1 := hm 1 (by omega) (by omega)
  have h2 := hm 2 (by omega) (by omega)
  have h3 := hm 3 (by omega) (by omega)
  have h4 := hm 4 (by omega) (by omega)
  have h5 := hm 5 (by omega) (by omega)
  dsimp [inputPrefixValue]
  omega

/-- Appendix C.1.1: "Time counts word operations."
The eight executable additions pack the original bits exactly, preserve every other cell,
and leave execution at the supplied continuation without halting. -/
theorem packInputPrefix_run (w : ℕ) (hw : 5 ≤ w) (post : Program) (s : State)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hm : ∀ i, 1 ≤ i → i ≤ 5 → s.mem i ≤ 1) :
    let t := (stepFn w noOracle (packInputPrefix ++ post))^[8] s
    t.pc = 8 ∧ t.halted = false ∧ t.time = s.time + 8 ∧
      t.mem 1 = inputPrefixValue s.mem ∧ ∀ a, a ≠ 1 → t.mem a = s.mem a := by
  have hpow : 32 ≤ 2 ^ w := by
    calc 32 = 2 ^ 5 := by norm_num
         _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have h1 := hm 1 (by omega) (by omega)
  have h2 := hm 2 (by omega) (by omega)
  have h3 := hm 3 (by omega) (by omega)
  have h4 := hm 4 (by omega) (by omega)
  have hmod1 : (s.mem 1 + s.mem 1) % 2 ^ w = 2 * s.mem 1 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hmod2 : (2 * s.mem 1 + s.mem 2) % 2 ^ w = 2 * s.mem 1 + s.mem 2 :=
    Nat.mod_eq_of_lt (by omega)
  have hmod3 : ((2 * s.mem 1 + s.mem 2) + (2 * s.mem 1 + s.mem 2)) % 2 ^ w =
      4 * s.mem 1 + 2 * s.mem 2 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hmod4 : (4 * s.mem 1 + 2 * s.mem 2 + s.mem 3) % 2 ^ w =
      4 * s.mem 1 + 2 * s.mem 2 + s.mem 3 := Nat.mod_eq_of_lt (by omega)
  have hmod5 : ((4 * s.mem 1 + 2 * s.mem 2 + s.mem 3) +
      (4 * s.mem 1 + 2 * s.mem 2 + s.mem 3)) % 2 ^ w =
      8 * s.mem 1 + 4 * s.mem 2 + 2 * s.mem 3 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hmod6 : (8 * s.mem 1 + 4 * s.mem 2 + 2 * s.mem 3 + s.mem 4) % 2 ^ w =
      8 * s.mem 1 + 4 * s.mem 2 + 2 * s.mem 3 + s.mem 4 := Nat.mod_eq_of_lt (by omega)
  have hmod7 : ((8 * s.mem 1 + 4 * s.mem 2 + 2 * s.mem 3 + s.mem 4) +
      (8 * s.mem 1 + 4 * s.mem 2 + 2 * s.mem 3 + s.mem 4)) % 2 ^ w =
      16 * s.mem 1 + 8 * s.mem 2 + 4 * s.mem 3 + 2 * s.mem 4 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hmod8 : (16 * s.mem 1 + 8 * s.mem 2 + 4 * s.mem 3 + 2 * s.mem 4 +
      s.mem 5) % 2 ^ w = inputPrefixValue s.mem := by
    exact Nat.mod_eq_of_lt (inputPrefixValue_lt hw s.mem hm)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Function.iterate_succ_apply, stepFn, packInputPrefix, hpc, hh,
    State.advance, Instr.exec, Finsupp.update_apply, hmod1, hmod2, hmod3, hmod4,
    hmod5, hmod6, hmod7, hmod8]
  intro a ha he
  exact False.elim (ha he)

/-- Complete executable entry block at code address zero. Cells 2, 4 and 5 are
scratch, protected by the prefix package. The descending loop copies and clears all
source cells above 5. The package is then decoded into caller cells 15, 12, 9, 6, 3.
The last jump enters `next`, with scratch cell 2 containing one; subroutine-lane
scratch cells 1 and 4 are zero. -/
def inputPrologue (next : ℕ) : Program :=
  packInputPrefix ++
  [.load 2 0 0 0, .const 4 5, .sub 2 2 4, .const 5 1,
   .jnz 2 14, .jnz 5 20,
   .load 4 2 1 5, .store 2 3 15 4, .const 4 0, .store 2 1 5 4,
   .sub 2 2 5, .jnz 5 12,
   .const 5 2,
   .mod 4 1 5, .store 2 0 15 4, .div 1 1 5,
   .mod 4 1 5, .store 2 0 12 4, .div 1 1 5,
   .mod 4 1 5, .store 2 0 9 4, .div 1 1 5,
   .mod 4 1 5, .store 2 0 6 4, .div 1 1 5,
   .mod 4 1 5, .store 2 0 3 4, .div 1 1 5,
   .const 4 0, .const 5 0, .const 2 1, .jnz 2 next]

/-- Appendix C.1.1: "Time counts word operations."
The executable input prologue has fixed length, independent of the input and word size. -/
theorem inputPrologue_length (next : ℕ) : (inputPrologue next).length = 40 := by
  simp [inputPrologue, packInputPrefix]

/-- Appendix C.1.1: "Bounds hold on every execution."
Input relocation uses only ordinary word-RAM instructions. -/
theorem inputPrologue_plain (next : ℕ) :
    (inputPrologue next).Deterministic ∧ (inputPrologue next).OracleFree := by
  constructor <;>
    simp [Program.Deterministic, Program.OracleFree, inputPrologue, packInputPrefix]

/-- Appendix C.1.1: "Multiword arithmetic is charged."
The saved package recovers every original bit by division and remainder. -/
theorem inputPrefixValue_decode (m : ℕ →₀ ℕ)
    (hm : ∀ i, 1 ≤ i → i ≤ 5 → m i ≤ 1) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 5) :
    inputPrefixValue m / 2 ^ (5 - i) % 2 = m i := by
  have h1 := hm 1 (by omega) (by omega)
  have h2 := hm 2 (by omega) (by omega)
  have h3 := hm 3 (by omega) (by omega)
  have h4 := hm 4 (by omega) (by omega)
  have h5 := hm 5 (by omega) (by omega)
  interval_cases i <;> norm_num [inputPrefixValue] <;> omega

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
 descriptions, output, and temporary storage."
Every positive physical cell of the initial image is a bit, including cells beyond the input. -/
theorem loadInput_positive_le_one (x : List Bool) (i : ℕ) (hi : 1 ≤ i) :
    loadInput x i ≤ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
  by_cases hj : j < x.length
  · rw [loadInput_bit x j hj]
    split <;> omega
  · rw [loadInput_bit_of_le x j (by omega)]
    omega

/-- Appendix C.1.1: "Time counts word operations."
One descending-loop body executes six instructions, moving its original source word
into the caller lane, clearing that source, and decrementing the loop counter. -/
theorem inputPrologue_loop_body (w next : ℕ) (post : Program) (s : State)
    (hpc : s.pc = 14) (hh : s.halted = false) (hone : s.mem 5 = 1)
    (hidx : 0 < s.mem 2) :
    let i := s.mem 2
    let t := (stepFn w noOracle (inputPrologue next ++ post))^[6] s
    t.pc = 12 ∧ t.halted = false ∧ t.time = s.time + 6 ∧
      t.mem = ((((s.mem.update (3 * i + 15) (s.mem (i + 5))).update (i + 5) 0).update
        4 0).update 2 (i - 1)) := by
  have hidx0 : s.mem 2 ≠ 0 := by omega
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp [Function.iterate_succ_apply, stepFn, inputPrologue, packInputPrefix,
    hpc, hh, State.advance, Instr.exec, Finsupp.update_apply, hone, hidx0]
  ext a
  simp only [Finsupp.update_apply]
  split_ifs <;> simp_all

end FasterSVP.GDD26.WordRAM.Compose
