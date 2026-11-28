import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileScalar

/-! Direct instructions with the compiler's explicit continuation jumps. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def atomicSeq : (is : Program) → is.Deterministic → Block
  | [], h => raw [] h
  | [i], h => raw [i] h
  | i :: j :: is, h => raw [i] (by
      intro z hz d
      have hz' : z = i := by simpa using hz
      subst z
      exact h i (by simp) d) ⋙ atomicSeq (j :: is) (by
        intro z hz d
        exact h z (List.mem_cons_of_mem _ hz) d)

theorem atomicSeq_length (is : Program) (hd : is.Deterministic) (hn : is ≠ []) : (atomicSeq is hd).length = 2 * is.length := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
      cases is with
      | nil => rfl
      | cons j is =>
          change 2 + (atomicSeq (j :: is) _).length = _
          erw [ih _ (by simp)]
          simp only [List.length_cons]; omega

theorem atomicSeq_trace (w p q B : ℕ) (C is : Program) (hdet : is.Deterministic) (hn : is ≠ [])
    (hc : CallCodeAt C p ((atomicSeq is hdet).code p q)) (W : Finset ℕ)
    (hd : ∀ i ∈ is, Direct W i) (hoW : oneReg ∉ W) (hb : ∀ a ∈ W, a < B)
    (M : Memory) (hm : usedCells M ≤ B) (ho : M oneReg = 1) :
    Trace w C B W p M (2 * is.length) q (directMemory w M is) := by
  induction is generalizing p M with
  | nil => contradiction
  | cons i is ih =>
      have hdi := hd i (by simp)
      have hid : Program.Deterministic [i] := by
        intro z hz d
        have hz' : z = i := by simpa using hz
        subst z
        exact hdet i (by simp) d
      obtain ⟨d, v, hdW, he⟩ := direct_effect hdi w p M
      have hmem : (i.exec w 0 M).2 = M.update d v := by rw [← exec_memory i w p M, he]
      have hnew : usedCells (M.update d v) ≤ B := usedCells_update_le _ _ _ _ hm (hb d hdW)
      have hOne : (M.update d v) oneReg = 1 := by
        rw [(outside_update W M d v hdW) _ hoW]; exact ho
      have hordinary : Ordinary i := by cases i <;> simp_all [Direct, Ordinary]
      cases is with
      | nil =>
          simpa only [directMemory, hmem, List.length_cons, List.length_nil, Nat.reduceMul] using
            raw_single_trace w p q B C i hid hc W M _ hordinary he hnew
              (outside_update W M d v hdW) hOne
      | cons j is =>
          have ht0 := raw_single_trace w p (p + 2) B C i hid
            (Block.codeAt_left hc) W M _ hordinary he hnew (outside_update W M d v hdW) hOne
          have ht1 := ih (p + 2) _ (by simp) (Block.codeAt_right hc)
            (by intro z hz; exact hd z (List.mem_cons_of_mem _ hz)) (M.update d v) hnew hOne
          simpa only [directMemory, hmem, List.length_cons, Nat.mul_add, Nat.mul_one,
            Nat.add_comm 2] using ht0.trans ht1

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
