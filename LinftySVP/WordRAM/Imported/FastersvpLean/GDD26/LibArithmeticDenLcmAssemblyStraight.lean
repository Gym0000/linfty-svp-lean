import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticTrace

/-! # Straight-line register setup with charged traces and memory frames -/

noncomputable section

namespace FasterSVP.GDD26.Lib.Binary.Machine

open WordRAM WordRAM.Compose

def Direct (W : Finset ℕ) : Instr → Prop
  | .const d _ | .add d _ _ | .addCarry d _ _ | .sub d _ _ | .mul d _ _ |
    .mulHigh d _ _ | .div d _ _ | .mod d _ _ | .lt d _ _ | .load d _ _ _ => d ∈ W
  | _ => False

theorem direct_effect {W i} (hi : Direct W i) (w pc : ℕ) (M : Memory) :
    ∃ d v, d ∈ W ∧ i.exec w pc M = (pc + 1, M.update d v) := by
  cases i <;> simp only [Direct] at hi
  all_goals first | contradiction | exact ⟨_, _, hi, rfl⟩

def directMemory (w : ℕ) : Memory → Program → Memory
  | M, [] => M
  | M, i :: is => directMemory w (i.exec w 0 M).2 is

theorem exec_memory (i : Instr) (w pc : ℕ) (M : Memory) :
    (i.exec w pc M).2 = (i.exec w 0 M).2 := by cases i <;> rfl

theorem straight_trace (w base B : ℕ) (C is : Program) (W : Finset ℕ)
    (hc : CallCodeAt C base is) (hplain : ∀ i ∈ is, Direct W i)
    (hbound : ∀ d ∈ W, d < B) (M : Memory) (hm : usedCells M ≤ B) :
    Trace w C B W base M is.length (base + is.length) (directMemory w M is) := by
  induction is generalizing base M with
  | nil => simpa [directMemory] using (Trace.nil (w := w) (C := C) (B := B) (W := W) base M)
  | cons i is ih =>
      obtain ⟨d, v, hdW, he⟩ := direct_effect (hplain i (by simp)) w base M
      have hmem : (i.exec w 0 M).2 = M.update d v := by
        rw [← exec_memory i w base M, he]
      have hcode : C[base]? = some i := by
        simpa only [Nat.add_zero, List.getElem?_cons_zero] using hc 0 (by simp)
      have htail : CallCodeAt C (base + 1) is := by
        intro j hj
        have ht := hc (j + 1) (by simp; omega)
        simpa only [List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using ht
      have hnew : usedCells (M.update d v) ≤ B :=
        usedCells_update_le M d v B hm (hbound d hdW)
      have hrest := ih (base + 1) htail (by intro j hj; exact hplain j (by simp [hj]))
        (M.update d v) hnew
      have ho : Ordinary i := by cases i <;> simp_all [Direct, Ordinary]
      have ht := Trace.cons i hcode ho he hnew (outside_update W M d v hdW) hrest
      simpa only [directMemory, hmem, List.length_cons, Nat.add_assoc, Nat.add_comm 1 is.length] using ht

end FasterSVP.GDD26.Lib.Binary.Machine
