import LinftySVP.WordRAM.CompilerInvariant
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileNativeNumber
import FastersvpLean.GDD26.ComposePrologueProof

/-! # Charged conversion of standard input into source descriptors

The first forty instructions are the frozen scratch-safe input relocation.
The remaining code reads the runtime length and walks the input backwards,
so writing a four-word descriptor cannot overwrite an unread input bit.
The two tagged magnitudes share the digit strings `[1]` and `[0,1]`.
The length header is converted by the executable native-number routine.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler.Input

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

def prefixCode : Program :=
  [.const (ar 112) 3, .const (ar 137) 2,
   .const (laneAddr 1 0) 1, .const (laneAddr 1 2) 1,
   .const (ar (ptr 1)) 0, .const (ar (len 1)) 0,
   .load (ar pointer) (ar pointer) 0 0,
   .const (ar sourcePC) 0]

def initialization : Block := raw prefixCode (by simp [prefixCode, Program.Deterministic])

def bitCode : Program :=
  [.load (ar (ptr 0)) (ar pointer) 3 0,
   .add (ar (len 0)) (ar (ptr 0)) oneReg,
   .const (ar (ptr 1)) 0, .const (ar (len 1)) 0]

def bitPrefix : Block := raw bitCode (by simp [bitCode, Program.Deterministic])

def bitBody : Block := bitPrefix ⋙ Memory.store tableBase pointer 0 1 ⋙ dec pointer

def bitsLoop : Block := loop (raw [] (by simp [Program.Deterministic])) bitBody (ar pointer)

def header : Block :=
  raw [.load (ar pointer) (ar pointer) 0 0] (by simp [Program.Deterministic]) ⋙
    number 0 pointer ⋙ set pointer 0 ⋙ Memory.store tableBase pointer 0 1

def body : Block := initialization ⋙ bitsLoop ⋙ header

/-- One fixed finite program, independent of the input bit string. -/
def program (next : ℕ) : Program := inputPrologue 40 ++ (body.code 40 next)

def capacity (cells digits : ℕ) : ℕ :=
  max (3 * (tableBase + 4 * cells)) (max (3 * digits) (ar 751 + 1))

def steps (n : ℕ) : ℕ :=
  34 + 7 * (n - 5) + 9 + 14 * n + 3 + (12 * n.bits.length + 19)

def writes (cells : ℕ) : Finset ℕ :=
  (Finset.range (3 * (tableBase + 4 * cells))) ∪ (Finset.range 752).image ar

def bitWrites : Finset ℕ := {ar (ptr 0), ar (len 0), ar (ptr 1), ar (len 1)}

def bitOut (w i : ℕ) (m : Machine.Memory) : Machine.Memory :=
  (Memory.written tableBase i 0 1 (directMemory w m bitCode)).update (ar pointer) (i - 1)

theorem bitPrefix_outside (w : ℕ) (m : Machine.Memory) :
    Outside bitWrites m (directMemory w m bitCode) := by
  intro a ha
  have hn : a ≠ ar (ptr 0) ∧ a ≠ ar (len 0) ∧
      a ≠ ar (ptr 1) ∧ a ≠ ar (len 1) := by simpa [bitWrites] using ha
  simp [bitCode, directMemory, Instr.exec, Finsupp.update_apply,
    hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]

theorem bitOut_outside (w i : ℕ) (m : Machine.Memory) :
    Outside (insert (ar pointer) (bitWrites ∪ Memory.tableCells tableBase i)) m (bitOut w i m) := by
  intro a ha
  have hn : a ≠ ar pointer ∧ a ∉ bitWrites ∧ a ∉ Memory.tableCells tableBase i := by
    simpa using ha
  simp only [bitOut, Finsupp.update_apply, hn.1, ↓reduceIte]
  rw [Memory.written_outside _ _ _ _ _ a hn.2.2]
  exact bitPrefix_outside w m a hn.2.1

theorem bitOut_native (w i j : ℕ) (m : Machine.Memory)
    (hj : j ≠ pointer ∧ j ≠ ptr 0 ∧ j ≠ len 0 ∧ j ≠ ptr 1 ∧ j ≠ len 1) :
    bitOut w i m (ar j) = m (ar j) := by
  apply bitOut_outside
  simp only [Finset.mem_insert, Finset.mem_union, bitWrites, Finset.mem_insert,
    Finset.mem_singleton, not_or, ar_eq_ar]
  refine ⟨hj.1, ⟨⟨hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2⟩, ?_⟩⟩
  rintro ha
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp ha
  exact Memory.address_ne_ar _ _ _ _ he

theorem bitOut_digit (w i a : ℕ) (m : Machine.Memory) :
    bitOut w i m (laneAddr 1 a) = m (laneAddr 1 a) := by
  apply bitOut_outside
  simp only [Finset.mem_insert, Finset.mem_union, bitWrites, Finset.mem_singleton, not_or]
  refine ⟨(ar_ne_lane _ 1 a (by decide)).symm,
    ⟨⟨(ar_ne_lane _ 1 a (by decide)).symm, (ar_ne_lane _ 1 a (by decide)).symm,
      (ar_ne_lane _ 1 a (by decide)).symm, (ar_ne_lane _ 1 a (by decide)).symm⟩, ?_⟩⟩
  rintro ha
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp ha
  dsimp [Memory.address, laneAddr] at he
  omega

theorem bitOut_low (w i a : ℕ) (m : Machine.Memory) (ha : a ≤ i) :
    bitOut w i m (laneAddr 0 a) = m (laneAddr 0 a) := by
  apply bitOut_outside
  simp only [Finset.mem_insert, Finset.mem_union, bitWrites, Finset.mem_singleton, not_or]
  refine ⟨(ar_ne_lane _ 0 a (by decide)).symm,
    ⟨⟨(ar_ne_lane _ 0 a (by decide)).symm, (ar_ne_lane _ 0 a (by decide)).symm,
      (ar_ne_lane _ 0 a (by decide)).symm, (ar_ne_lane _ 0 a (by decide)).symm⟩, ?_⟩⟩
  rintro h
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
  dsimp [Memory.address, laneAddr, tableBase] at he
  omega

theorem bitOut_preserves_descriptor (w i a : ℕ) (m : Machine.Memory)
    (value : Signed.Pair) (hne : a ≠ i)
    (h : Memory.Descriptor tableBase a value 3 m) :
    Memory.Descriptor tableBase a value 3 (bitOut w i m) := by
  have hf : Memory.Frame 3 m (directMemory w m bitCode) := by
    constructor
    · intro a
      apply bitPrefix_outside
      simp [bitWrites, (ar_ne_lane _ 0 a (by decide)).symm]
    · intro a ha
      apply bitPrefix_outside
      simp [bitWrites, (ar_ne_lane _ 1 a (by decide)).symm]
  have hs := Memory.written_preserves_descriptor (positiveSlot := 0) (negativeSlot := 1)
    hne (h.frame hf le_rfl)
  apply hs.frame (out := bitOut w i m) ?_ le_rfl
  constructor
  · intro a; simp [bitOut, Finsupp.update_apply, (ar_ne_lane pointer 0 a (by decide)).symm]
  · intro a ha; simp [bitOut, Finsupp.update_apply, (ar_ne_lane pointer 1 a (by decide)).symm]

theorem bitPrefix_effect (w : ℕ) (m : Machine.Memory) (i b : ℕ)
    (hi : m (ar pointer) = i) (hb : m (laneAddr 0 i) = b)
    (ho : m oneReg = 1) (hw : b + 1 < 2 ^ w) :
    directMemory w m bitCode =
      (((m.update (ar (ptr 0)) b).update (ar (len 0)) (b + 1)).update
        (ar (ptr 1)) 0).update (ar (len 1)) 0 := by
  norm_num [ar, pointer, ptr, len, laneAddr, oneReg] at hi hb ho ⊢
  simp [bitCode, directMemory, Instr.exec, Finsupp.update_apply,
    ar, pointer, ptr, len, laneAddr, oneReg, hi, hb, ho, Nat.mod_eq_of_lt hw]

theorem bitPrefix_trace (w B p q : ℕ) (C : Program)
    (hc : CallCodeAt C p (bitPrefix.code p q)) (m : Machine.Memory)
    (ho : m oneReg = 1) (hm : usedCells m ≤ B) (hB : ar 751 < B) :
    Trace w C B bitWrites p m 5 q (directMemory w m bitCode) := by
  apply Block.raw_trace bitCode _ w p q B C hc bitWrites
  · intro i hi
    simp only [bitCode, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [Direct, bitWrites]
  · intro a ha
    simp only [bitWrites, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> dsimp [ar, laneAddr, ptr, len] at * <;> omega
  · exact hm
  · simp [bitCode, directMemory, Instr.exec, Finsupp.update_apply, one_ne_ar, ho]

theorem bitBody_trace (w B p q cells i b : ℕ) (C : Program)
    (hc : CallCodeAt C p (bitBody.code p q)) (m : Machine.Memory)
    (hi : m (ar pointer) = i) (hb : m (laneAddr 0 i) = b)
    (ho : m oneReg = 1) (hm : usedCells m ≤ B)
    (hB : ar 751 < B) (hcap : 3 * (tableBase + 4 * cells) ≤ B)
    (hic : i < cells) (hw : b + 1 < 2 ^ w) (hbit : b ≤ 1)
    (hdigit : m (laneAddr 1 0) = 1 ∧ m (laneAddr 1 1) = 0 ∧ m (laneAddr 1 2) = 1) :
    ∃ out, Trace w C B (writes cells) p m 12 q out ∧
      out (ar pointer) = i - 1 ∧
      Memory.Descriptor tableBase i (Signed.Pair.encode (b + 1 : ℕ)) 3 out ∧
      Memory.Frame 3 (Memory.written tableBase i 0 1 (directMemory w m bitCode)) out ∧
      out = bitOut w i m := by
  let mid := directMemory w m bitCode
  have hmid := bitPrefix_effect w m i b hi hb ho hw
  have hp := bitPrefix_trace w B p (p + bitPrefix.length) C (Block.codeAt_left hc) m ho hm hB
  have hmo : mid oneReg = 1 := by
    dsimp [mid]; rw [hmid]
    simp [Finsupp.update_apply, one_ne_ar, ho]
  have hmi : mid (ar pointer) = i := by
    dsimp [mid]; rw [hmid]
    simpa [Finsupp.update_apply, ar_eq_ar, pointer, ptr, len] using hi
  have hs := Memory.store_trace tableBase pointer 0 1 i cells w B
    (p + bitPrefix.length) (p + bitPrefix.length + 5) C
    (Block.codeAt_left (Block.codeAt_right hc)) mid hmi hmo hic hcap (hp.bound hm)
  let stored := Memory.written tableBase i 0 1 mid
  have hso : stored oneReg = 1 := by
    apply (Memory.written_outside tableBase i 0 1 mid oneReg ?_).trans hmo
    simp only [Memory.tableCells, Finset.mem_image, not_exists, not_and]
    intro j hj he
    dsimp [Memory.address, oneReg, laneAddr] at he
    omega
  have hsi : stored (ar pointer) = i := by
    apply (Memory.written_outside tableBase i 0 1 mid (ar pointer) ?_).trans hmi
    simp only [Memory.tableCells, Finset.mem_image, not_exists, not_and]
    intro j hj he
    exact Memory.address_ne_ar _ _ _ _ he
  have hd := raw_single_trace w (p + bitPrefix.length + 5) q B C
    (.sub (ar pointer) (ar pointer) oneReg) (by simp [Program.Deterministic])
    (Block.codeAt_right (Block.codeAt_right hc)) (writes cells) stored
    (stored.update (ar pointer) (i - 1)) (by simp [Ordinary])
    (by simp [Instr.exec, hsi, hso])
    (usedCells_update_le _ _ _ _ (hs.bound (hp.bound hm)) (by
      dsimp [ar, laneAddr, pointer] at *; omega))
    (outside_update _ _ _ _ (by simp [writes, pointer]))
    (by simp [Finsupp.update_apply, one_ne_ar, hso])
  have hwp : bitWrites ⊆ writes cells := by
    intro a ha
    simp only [bitWrites, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      apply Finset.mem_union_right <;>
      exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by decide), rfl⟩
  have hws : Memory.tableCells tableBase i ⊆ writes cells := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_union_left
    exact Finset.mem_range.mpr (Memory.address_lt hic (Finset.mem_range.mp hj))
  refine ⟨stored.update (ar pointer) (i - 1), ?_, by simp, ?_, ?_, rfl⟩
  · convert ((hp.weaken hwp).trans (hs.weaken hws)).trans hd using 1
  · have hf : Memory.Frame 3 stored (stored.update (ar pointer) (i - 1)) := by
      constructor
      · intro a; simp [Finsupp.update_apply, (ar_ne_lane pointer 0 a (by decide)).symm]
      · intro a ha; simp [Finsupp.update_apply, (ar_ne_lane pointer 1 a (by decide)).symm]
    apply (Memory.written_descriptor (base := tableBase) (cell := i)
      (positiveSlot := 0) (negativeSlot := 1) (frontier := 3) ?_ ?_ ?_).frame hf le_rfl
    · rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      all_goals constructor
      all_goals dsimp only [mid]; rw [hmid]
      all_goals norm_num [Signed.PairAt, Signed.Pair.encode,
        Finsupp.update_apply, ar_eq_ar, ptr, len,
        (show Nat.bits 2 = [false, true] by decide), DigitsAt]
      all_goals try (intro j hj; interval_cases j)
      all_goals norm_num [ar, ptr, len, laneAddr, digit] at hdigit ⊢
      all_goals first | exact hdigit.1 | exact hdigit.2.1 | exact hdigit.2.2
    · dsimp only [mid]; rw [hmid]
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
        norm_num [Finsupp.update_apply, ar_eq_ar, ptr, len, Signed.Pair.encode,
          (show Nat.bits 2 = [false, true] by decide)]
    · dsimp only [mid]; rw [hmid]
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
        norm_num [Finsupp.update_apply, ar_eq_ar, ptr, len, Signed.Pair.encode]
  · constructor
    · intro a; simp [stored, mid, Finsupp.update_apply, (ar_ne_lane pointer 0 a (by decide)).symm]
    · intro a ha; simp [stored, mid, Finsupp.update_apply, (ar_ne_lane pointer 1 a (by decide)).symm]

end LinftySVP.WordRAM.Compiler.Input
