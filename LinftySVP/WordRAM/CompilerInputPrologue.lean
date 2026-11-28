import LinftySVP.WordRAM.CompilerInputHeader

/-! The entire standard input ABI, from the standard RAM initial state to the
compiler invariant. The theorem charges relocation, every loop test, descriptor
write, runtime length encoding, and all continuation jumps. -/

noncomputable section

namespace LinftySVP.WordRAM.Compiler.Input

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

theorem writes_bound (cells B : ℕ) (hB : ar 751 < B)
    (hcap : 3 * (tableBase + 4 * cells) ≤ B) : writes cells ⊆ Finset.range B := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_range.mpr ((Finset.mem_range.mp ha).trans_le hcap)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by dsimp [ar, laneAddr] at *; omega)

theorem body_trace (x : List Bool) (cells w B p q : ℕ) (C : Program)
    (hc : CallCodeAt C p (body.code p q)) (m : Machine.Memory)
    (h : InputReady (loadInput x) m) (hxc : x.length < cells)
    (hm : usedCells m ≤ B) (hB : ar 751 < B)
    (hcap : 3 * (tableBase + 4 * cells) ≤ B)
    (ha : 3 * (3 + x.length.bits.length) ≤ B)
    (hw : 3 + x.length.bits.length < 2 ^ w) :
    ∃ out, Trace w C B (Finset.range B) p m
      (9 + (14 * x.length + 3) + (12 * x.length.bits.length + 19)) q out ∧
      MemoryInvariant cells (Algorithm.loadBits x) out ∧
      out (ar 112) = 3 + x.length.bits.length ∧ out (ar sourcePC) = 0 := by
  have hi := initialization_trace w B p _ C (Block.codeAt_left hc) m h.2.2.1 hm hB
  obtain ⟨middle, hb, hmiddle⟩ := bitsLoop_trace x cells x.length w B _ _ C
    (Block.codeAt_left (Block.codeAt_right hc)) le_rfl hxc hB hcap (by omega)
    _ (initialization_stage x cells w m h (by omega)) (hi.bound hm)
  obtain ⟨out, hh, hinvariant, hf, hpc⟩ := header_trace x cells w B _ q C
    (Block.codeAt_right (Block.codeAt_right hc)) middle hmiddle hxc (hb.bound (hi.bound hm))
    hB hcap ha hw
  have hI : initializationWrites ⊆ Finset.range B := by
    intro a ha
    simp only [initializationWrites, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_range.mpr (by
        dsimp [ar, laneAddr, pointer, sourcePC, ptr, len] at *; omega)
  exact ⟨out, ((hi.weaken hI).trans (hb.weaken (writes_bound cells B hB hcap))).trans hh,
    hinvariant, hf, hpc⟩

theorem loadInput_usedCells (x : List Bool) : usedCells (loadInput x) ≤ x.length + 1 := by
  apply (usedCells_le_iff _ _).mpr
  intro a ha
  by_contra hn
  have hz := loadInput_bit_of_le x (a - 1) (by omega)
  have he : 1 + (a - 1) = a := by omega
  rw [he] at hz
  exact ha hz

theorem ready_usedCells (x : List Bool) (m : Machine.Memory)
    (h : InputReady (loadInput x) m) (B : ℕ)
    (hB : 3 ≤ B) (hlen : 3 * (x.length + 1) ≤ B) : usedCells m ≤ B := by
  apply (usedCells_le_iff _ _).mpr
  intro a ha
  by_contra hn
  have hr := Nat.mod_lt a (by decide : 0 < 3)
  interval_cases hh : a % 3
  · have hae : a = laneAddr 0 (a / 3) := by dsimp [laneAddr]; omega
    rw [hae, h.1] at ha
    have hz := loadInput_bit_of_le x (a / 3 - 1) (by omega)
    have heq : 1 + (a / 3 - 1) = a / 3 := by omega
    rw [heq] at hz
    exact ha hz
  · have hae : a = laneAddr 1 (a / 3) := by dsimp [laneAddr]; omega
    rw [hae, h.2.1] at ha
    exact ha rfl
  · have hae : a = laneAddr 2 (a / 3) := by dsimp [laneAddr]; omega
    rw [hae, h.2.2.2 _ (by omega)] at ha
    exact ha rfl

theorem program_plain (next : ℕ) :
    (program next).Deterministic ∧ (program next).OracleFree := by
  constructor
  · intro i hi d
    rcases List.mem_append.mp hi with hi | hi
    · exact (inputPrologue_plain 40).1 i hi d
    · exact body.deterministic 40 next i hi d
  · intro i hi a
    rcases List.mem_append.mp hi with hi | hi
    · exact (inputPrologue_plain 40).2 i hi a
    · have hiBody : (body.code 40 next).OracleFree := by
        simp [body, initialization, prefixCode, bitsLoop, bitBody, bitPrefix, bitCode,
          header, number, Block.seq, Block.raw, Block.loop, mov,
          FasterSVP.GDD26.WordRAM.LibWordSize.Compile.set,
          Memory.store, Memory.storeCode, dec,
          FasterSVP.GDD26.WordRAM.LibWordSize.Compile.store,
          inc, Program.OracleFree]
      exact hiBody i hi a

theorem program_length (next : ℕ) : (program next).length = 92 := by rfl

theorem bitLength_le (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr n.lt_two_pow_self

/-- A linear ABI time bound; the exact cost remains available through `steps`. -/
theorem steps_linear (n : ℕ) : steps n ≤ 33 * n + 65 := by
  have hb := bitLength_le n
  dsimp [steps]
  omega

/-- Input data never makes the dense capacity exceed the source table and
fixed register bank. In particular, this bound uses the address range `cells`. -/
theorem capacity_input_eq (n cells : ℕ) (h : n < cells) :
    capacity cells (3 + n.bits.length) = max (3 + 12 * cells) 2259 := by
  have hb := bitLength_le n
  dsimp [capacity, tableBase, ar, laneAddr]
  omega

/-- The standard 0/1 target input is actually converted to the public source's
1/2-tagged memory. Runtime length is encoded by a real division/remainder loop.
The program text does not depend on `x`, `cells`, the width, or the capacity. -/
theorem run (x : List Bool) (cells w next : ℕ) (post : Program)
    (hw5 : 5 ≤ w) (hxc : x.length < cells)
    (hw : capacity cells (3 + x.length.bits.length) < 2 ^ w) :
    let C := program next ++ post
    let t := (stepFn w noOracle C)^[steps x.length] (init w (loadInput x))
    t.pc = next ∧ t.halted = false ∧ t.time = steps x.length ∧
      t.peak ≤ w * capacity cells (3 + x.length.bits.length) ∧
      usedCells t.mem ≤ capacity cells (3 + x.length.bits.length) ∧
      MemoryInvariant cells (Algorithm.loadBits x) t.mem ∧
      t.mem (ar 112) = 3 + x.length.bits.length ∧ t.mem (ar sourcePC) = 0 := by
  let B := capacity cells (3 + x.length.bits.length)
  let C := program next ++ post
  let n := 34 + 7 * (x.length - 5)
  let s := (stepFn w noOracle C)^[n] (init w (loadInput x))
  have hBC : ar 751 < B := by dsimp [B, capacity]; omega
  have hBT : 3 * (tableBase + 4 * cells) ≤ B := by dsimp [B, capacity]; omega
  have hBD : 3 * (3 + x.length.bits.length) ≤ B := by dsimp [B, capacity]; omega
  have hC : C = inputPrologue 40 ++ (body.code 40 next ++ post) := by
    simp [C, program, List.append_assoc]
  have hs := inputPrologue_run w 40 hw5 (body.code 40 next ++ post) x
  change s.pc = 40 ∧ s.halted = false ∧ s.time = n ∧
    InputReady (loadInput x) s.mem ∧
    s.peak ≤ w * (3 * usedCells (loadInput x) + 18) at hs
  have hc : CallCodeAt C 40 (body.code 40 next) := by
    rw [hC]
    simpa only [inputPrologue_length] using
      callCodeAt_append (inputPrologue 40) (body.code 40 next) post
  have hsB : usedCells s.mem ≤ B := ready_usedCells x s.mem hs.2.2.2.1 B
    (by dsimp [ar, laneAddr] at hBC; omega)
    (by dsimp [tableBase] at hBT; omega)
  obtain ⟨out, ht, hi, hf, hpc⟩ := body_trace x cells w B 40 next C hc s.mem hs.2.2.2.1
    hxc hsB hBC hBT hBD (by omega)
  have hbody := trace_run_peak ht noOracle s hs.1 hs.2.1 rfl
  have hspace : 3 * usedCells (loadInput x) + 18 ≤ B := by
    have hu := loadInput_usedCells x
    dsimp [tableBase] at hBT
    dsimp [ar, laneAddr] at hBC
    omega
  have hpeak : s.peak ≤ w * B := hs.2.2.2.2.trans (Nat.mul_le_mul_left w hspace)
  have he : steps x.length =
      (9 + (14 * x.length + 3) + (12 * x.length.bits.length + 19)) + n := by
    simp only [steps, n]; omega
  dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [he, Function.iterate_add_apply]
  change ((stepFn w noOracle C)^[9 + (14 * x.length + 3) +
    (12 * x.length.bits.length + 19)] s).pc = _ ∧ _
  refine ⟨hbody.1, hbody.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbody.2.2.2.1, hs.2.2.1]
    simp only [steps, n]; omega
  · exact hbody.2.2.2.2.trans (max_le hpeak le_rfl)
  · rw [hbody.2.2.1]
    exact ht.bound hsB
  · rw [hbody.2.2.1]; exact hi
  · rw [hbody.2.2.1]; exact hf
  · rw [hbody.2.2.1]; exact hpc

end LinftySVP.WordRAM.Compiler.Input
