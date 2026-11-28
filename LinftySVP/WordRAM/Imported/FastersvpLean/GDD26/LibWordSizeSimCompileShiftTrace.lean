import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileShiftSetup
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileShiftLoop
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileNormalizeTrace

/-! The exact physical shift-in operation for a restoring division trial. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem shift_trace (w p q B src f : ℕ) (b : Bool) (C : Program)
    (hc : CallCodeAt C p ((shiftIn 20 342 21).code p q)) (xs : List Bool) (M : Memory)
    (hp : M (ar (ptr 20)) = src) (hn : M (ar (len 20)) = xs.length) (hd : DigitsAt 1 xs src M)
    (hx : src + xs.length ≤ f) (hf : M (ar 112) = f) (hb : M (ar 342) = digit b)
    (ho : M oneReg = 1) (hw : f + (xs.length + 1) < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + (xs.length + 1)) ≤ B) :
    ∃ nt N, nt ≤ 27 * xs.length + 49 ∧ Trace w C B (shiftFrame f xs.length) p M nt q N ∧
      N (ar (ptr 21)) = f ∧ N (ar (len 21)) = (normalizeDigits (b :: xs)).length ∧
      N (ar 112) = f + (xs.length + 1) ∧ DigitsAt 1 (normalizeDigits (b :: xs)) f N := by
  let W := shiftFrame f xs.length
  have hc' : CallCodeAt C p ((shiftSetup ⋙ shiftCopy ⋙ normalize 21).code p q) := by
    simpa only [shiftIn, shiftSetup, shiftCopy, shiftCopyBody, Block.seq, List.append_assoc, Nat.add_assoc] using hc
  obtain ⟨R, ht0, hRp, hRn, hRf, hRi, hRdst, hRb⟩ := shift_setup_trace w p _ B f xs.length b C
    (Block.codeAt_left hc') M hn hf hb ho hw hm hB ha
  have hRsrc : R (ar (ptr 20)) = src := (ht0.outside _ (shiftFrame_off_register (by decide))).trans hp
  have hRlen : R (ar (len 20)) = xs.length := (ht0.outside _ (shiftFrame_off_register (by decide))).trans hn
  have hRo : R oneReg = 1 := (ht0.outside _ (shiftFrame_off_one _ _)).trans ho
  have hRd : DigitsAt 1 xs src R := by
    intro i hi
    rw [ht0.outside _ (shiftFrame_off_below (by omega))]
    exact hd i hi
  have hc1 := Block.codeAt_right (a := shiftSetup) hc'
  obtain ⟨nl, S, hnl, ht1, hSd⟩ := shift_copy_trace w _ _ B src f C (Block.codeAt_left hc1) xs hx
    (by omega) hB (by omega) xs.length 0 R (by omega) hRsrc hRlen hRi (by simpa using hRdst) hRo hRd
    (by intro j hj; omega) (ht0.bound hm)
  have hSp : S (ar (ptr 21)) = f := (ht1.outside _ (shiftCopyFrame_off_register (by decide))).trans hRp
  have hSn : S (ar (len 21)) = xs.length + 1 := (ht1.outside _ (shiftCopyFrame_off_register (by decide))).trans hRn
  have hSf : S (ar 112) = f + (xs.length + 1) := (ht1.outside _ (shiftCopyFrame_off_register (by decide))).trans hRf
  have hSo : S oneReg = 1 := (ht1.outside _ (shiftCopyFrame_off_one _ _)).trans hRo
  have hScons : DigitsAt 1 (b :: xs) f S := by
    intro i hi
    cases i with
    | zero => simpa using (ht1.outside _ (shiftCopyFrame_off_below le_rfl)).trans hRb
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1 i] using hSd i (by simp at hi; omega)
  obtain ⟨nn, N, hnn, ht2, hNn⟩ := normalize_trace w _ q B 21 f C (Block.codeAt_right (a := shiftCopy) hc1)
    (b :: xs) S (by decide) hSp (by simpa using hSn) hScons hSo (by simpa using hw)
    (ht1.bound (ht0.bound hm)) (digitScratch_bound hB (by omega))
  have hsub : normalizeFrame 21 ⊆ W := by
    intro a ha
    simp only [normalizeFrame, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_right _ (shiftScratch_mem (by omega))
    · exact Finset.mem_union_right _ (shiftScratch_mem (by omega))
    · exact Finset.mem_union_right _ (shiftScratch_mem (by omega))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  refine ⟨18 + nl + nn, N, by simp at hnn; omega,
    (ht0.trans (ht1.weaken (shiftCopyFrame_sub f xs.length))).trans (ht2.weaken hsub),
    (ht2.outside _ (normalizeFrame_off_register (by decide))).trans hSp, hNn,
    (ht2.outside _ (normalizeFrame_off_register (by decide))).trans hSf, ?_⟩
  intro i hi
  rw [ht2.outside _ (normalizeFrame_off_lane _ _ _ (by decide))]
  exact digits_normalize hScons i hi

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
