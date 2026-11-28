import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileTrace

/-! Small physical instructions, with their explicit continuation jumps. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine

theorem raw_single_trace (w p q B : ℕ) (C : Program) (i : Instr)
    (hi : Program.Deterministic [i])
    (hc : CallCodeAt C p ((Block.raw [i] hi).code p q))
    (W : Finset ℕ) (M N : Memory) (ho : Ordinary i)
    (he : i.exec w p M = (p + 1, N)) (hm : usedCells N ≤ B)
    (hf : Outside W M N) (hone : N oneReg = 1) :
    Trace w C B W p M 2 q N := by
  have h0 := hc 0 (by simp only [Block.raw, List.length_append,
    List.length_cons, List.length_nil]; omega)
  have h1 := hc 1 (by simp only [Block.raw, List.length_append,
    List.length_cons, List.length_nil]; omega)
  simp only [Nat.add_zero, Block.raw_single_get_zero, Block.raw_single_get_one] at h0 h1
  exact .cons i h0 ho he hm hf
    (.cons (.jnz oneReg q) h1 (by simp [Ordinary])
      (by simp [Instr.exec, hone]) hm (outside_refl _ _) (.nil _ _))

theorem set_trace (w p q B d v : ℕ) (C : Program)
    (hc : CallCodeAt C p ((set d v).code p q))
    (W : Finset ℕ) (M : Memory) (hd : ar d ∈ W) (hb : ar d < B)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1) (hv : v < 2 ^ w) :
    Trace w C B W p M 2 q (M.update (ar d) v) := by
  apply raw_single_trace w p q B C _ _ hc W M _ (by simp [Ordinary])
  · simp only [Instr.exec, Nat.mod_eq_of_lt hv]
  · exact usedCells_update_le M _ _ B hm hb
  · exact outside_update W M _ _ hd
  · simp [Finsupp.update_apply, one_ne_ar, ho]

theorem mov_trace (w p q B d a : ℕ) (C : Program)
    (hc : CallCodeAt C p ((mov d a).code p q))
    (W : Finset ℕ) (M : Memory) (hd : ar d ∈ W) (hb : ar d < B)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1) :
    Trace w C B W p M 2 q (M.update (ar d) (M (ar a))) := by
  apply raw_single_trace w p q B C _ _ hc W M _ (by simp [Ordinary])
  · simp only [Instr.exec, Nat.zero_mul, Nat.zero_add]
  · exact usedCells_update_le M _ _ B hm hb
  · exact outside_update W M _ _ hd
  · simp [Finsupp.update_apply, one_ne_ar, ho]

theorem inc_trace (w p q B d : ℕ) (C : Program)
    (hc : CallCodeAt C p ((inc d).code p q))
    (W : Finset ℕ) (M : Memory) (hd : ar d ∈ W) (hb : ar d < B)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1)
    (hv : M (ar d) + 1 < 2 ^ w) :
    Trace w C B W p M 2 q (M.update (ar d) (M (ar d) + 1)) := by
  apply raw_single_trace w p q B C _ _ hc W M _ (by simp [Ordinary])
  · simp only [Instr.exec, ho, Nat.mod_eq_of_lt hv]
  · exact usedCells_update_le M _ _ B hm hb
  · exact outside_update W M _ _ hd
  · simp [Finsupp.update_apply, one_ne_ar, ho]

theorem store_trace (w p q B a lane v : ℕ) (C : Program)
    (hc : CallCodeAt C p ((store a lane v).code p q))
    (W : Finset ℕ) (M : Memory) (hlane : lane < 2)
    (hd : laneAddr lane (M (ar a)) ∈ W)
    (hb : laneAddr lane (M (ar a)) < B)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1) :
    Trace w C B W p M 2 q
      (M.update (laneAddr lane (M (ar a))) (M (ar v))) := by
  apply raw_single_trace w p q B C _ _ hc W M _ (by simp [Ordinary])
  · rfl
  · exact usedCells_update_le M _ _ B hm hb
  · exact outside_update W M _ _ hd
  · have hne : oneReg ≠ laneAddr lane (M (ar a)) := by
      dsimp [oneReg, laneAddr]; omega
    simp [Finsupp.update_apply, hne, ho]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
