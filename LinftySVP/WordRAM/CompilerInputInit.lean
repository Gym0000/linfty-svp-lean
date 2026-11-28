import LinftySVP.WordRAM.CompilerInputLoop

noncomputable section

namespace LinftySVP.WordRAM.Compiler.Input

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

def initializationWrites : Finset ℕ :=
  {ar 112, ar 137, laneAddr 1 0, laneAddr 1 2,
   ar (ptr 1), ar (len 1), ar pointer, ar sourcePC}

theorem initialization_lane0 (w : ℕ) (m : Machine.Memory) (a : ℕ) :
    directMemory w m prefixCode (laneAddr 0 a) = m (laneAddr 0 a) := by
  simp [prefixCode, directMemory, Instr.exec, Finsupp.update_apply,
    (ar_ne_lane _ 0 a (by decide)).symm,
    show laneAddr 0 a ≠ laneAddr 1 0 by dsimp [laneAddr]; omega,
    show laneAddr 0 a ≠ laneAddr 1 2 by dsimp [laneAddr]; omega]

theorem initialization_trace (w B p q : ℕ) (C : Program)
    (hc : CallCodeAt C p (initialization.code p q)) (m : Machine.Memory)
    (ho : m oneReg = 1) (hm : usedCells m ≤ B) (hB : ar 751 < B) :
    Trace w C B initializationWrites p m 9 q (directMemory w m prefixCode) := by
  apply Block.raw_trace prefixCode _ w p q B C hc initializationWrites
  · intro i hi
    simp only [prefixCode, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Direct, initializationWrites]
  · intro a ha
    simp only [initializationWrites, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp [ar, laneAddr, pointer, sourcePC, ptr, len] at * <;> omega
  · exact hm
  · simp [prefixCode, directMemory, Instr.exec, Finsupp.update_apply,
      one_ne_ar, oneReg, laneAddr] at ho ⊢
    exact ho

theorem initialization_stage (x : List Bool) (cells w : ℕ) (m : Machine.Memory)
    (h : InputReady (loadInput x) m) (hw : 3 < 2 ^ w) :
    Stage x cells x.length (directMemory w m prefixCode) := by
  have hmod1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have hmod2 : 2 % 2 ^ w = 2 := Nat.mod_eq_of_lt (by omega)
  have hmod3 : 3 % 2 ^ w = 3 := Nat.mod_eq_of_lt hw
  have hdata := h.1
  have hzero := h.2.1
  have hone := h.2.2.1
  have hhigh := h.2.2.2
  have hhead : m 0 = x.length := by simpa [laneAddr] using hdata 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [prefixCode, directMemory, Instr.exec, Finsupp.update_apply,
      ar, pointer, ptr, len, sourcePC, laneAddr, hhead]
  · simpa [prefixCode, directMemory, Instr.exec, Finsupp.update_apply,
      ar, pointer, ptr, len, sourcePC, oneReg, laneAddr] using hone
  · simp [prefixCode, directMemory, Instr.exec, Finsupp.update_apply,
      ar, pointer, ptr, len, sourcePC, laneAddr, hmod2]
  · simp [prefixCode, directMemory, Instr.exec, Finsupp.update_apply,
      ar, pointer, ptr, len, sourcePC, laneAddr, hmod3]
  · norm_num [prefixCode, directMemory, Instr.exec, Finsupp.update_apply,
      ar, pointer, ptr, len, sourcePC, laneAddr, hmod1]
    exact hzero 1
  · rw [initialization_lane0]
    simpa [laneAddr] using hhead
  · intro a ha hi
    rw [initialization_lane0]
    exact hdata a
  · intro a ha hac
    rw [loadBits_zero x a ha]
    have hfield (j : ℕ) (hj : j < 4) :
        directMemory w m prefixCode (Memory.address tableBase a j) = 0 := by
      rw [Memory.address, initialization_lane0, hdata]
      have hz := loadInput_bit_of_le x (tableBase + 4 * a + j - 1) (by
        dsimp [tableBase]; omega)
      simpa only [show 1 + (tableBase + 4 * a + j - 1) = tableBase + 4 * a + j by
        dsimp [tableBase]; omega] using hz
    constructor
    · refine ⟨0, hfield 0 (by decide), ?_, ?_, by decide⟩
      · simpa [Signed.Pair.encode] using hfield 1 (by decide)
      · simp [DigitsAt, Signed.Pair.encode]
    · refine ⟨0, hfield 2 (by decide), ?_, ?_, by decide⟩
      · simpa [Signed.Pair.encode] using hfield 3 (by decide)
      · simp [DigitsAt, Signed.Pair.encode]
  · simp [prefixCode, directMemory, Instr.exec, Finsupp.update_apply,
      ar, pointer, ptr, len, sourcePC, laneAddr]
  · simp [prefixCode, directMemory, Instr.exec, Finsupp.update_apply,
      ar, pointer, ptr, len, sourcePC, laneAddr]
  · simp [prefixCode, directMemory, Instr.exec]
  · intro j hj
    have hh : m (ar j) = 0 := hhigh (j + 1) (by omega)
    dsimp [ar, laneAddr] at hh
    simp only [prefixCode, directMemory, Instr.exec, Finsupp.update_apply]
    norm_num [ar, pointer, ptr, len, sourcePC, laneAddr]
    split_ifs <;> first | omega | exact hh | (intros; exact hh)

end LinftySVP.WordRAM.Compiler.Input
