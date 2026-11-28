import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileGatherLookup
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithmetic
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimValues
import FastersvpLean.GDD26.ComposeCopyProof
import FastersvpLean.GDD26.ComposeBase
import FastersvpLean.GDD26.EncodingLemmas

/-! Full physical gather, from allocation through the exact Boolean string. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem allocate_trace (w p q B s r f n : ℕ) (C : Program)
    (hc : CallCodeAt C p ((allocate s r).code p q)) (W : Finset ℕ) (M : Memory)
    (hs : s < 50) (hr : r ≠ ptr s ∧ r ≠ len s)
    (hW : ar (ptr s) ∈ W ∧ ar (len s) ∈ W ∧ ar 112 ∈ W)
    (hB : ar (ptr s) < B ∧ ar (len s) < B ∧ ar 112 < B)
    (hf : M (ar 112) = f) (hn : M (ar r) = n) (ho : M oneReg = 1)
    (hw : f + n < 2 ^ w) (hm : usedCells M ≤ B) :
    Trace w C B W p M 6 q
      (((M.update (ar (ptr s)) f).update (ar (len s)) n).update (ar 112) (f + n)) := by
  let R := M.update (ar (ptr s)) f
  let S := R.update (ar (len s)) n
  have hp : 112 ≠ ptr s := by dsimp [ptr]; omega
  have hl : 112 ≠ len s := by dsimp [len]; omega
  have ht0 : Trace w C B W p M 2 (p + 2) R := by
    simpa only [hf, mov_length] using mov_trace w p _ B (ptr s) 112 C
      (Block.codeAt_left hc) W M hW.1 hB.1 hm ho
  have hc1 := Block.codeAt_right hc
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
  have hRn : R (ar r) = n := by simp [R, Finsupp.update_apply, ar_eq_ar, hr.1, hn]
  have ht1 : Trace w C B W (p + 2) R 2 (p + 2 + 2) S := by
    simpa only [hRn, mov_length] using mov_trace w _ _ B (len s) r C
      (Block.codeAt_left hc1) W R hW.2.1 hB.2.1 (ht0.bound hm) hRo
  have hSo : S oneReg = 1 := by simp [S, Finsupp.update_apply, one_ne_ar, hRo]
  have hSf : S (ar 112) = f := by simp [S, R, Finsupp.update_apply, ar_eq_ar, hp, hl, hf]
  have hSn : S (ar r) = n := by simp [S, R, Finsupp.update_apply, ar_eq_ar, hr.1, hr.2, hn]
  have ht2 := add_trace w _ q B 112 112 r C (Block.codeAt_right hc1) W S
    hW.2.2 hB.2.2 (ht1.bound (ht0.bound hm)) hSo (by rw [hSf, hSn]; exact hw)
  simpa only [hSf, hSn] using (ht0.trans ht1).trans ht2

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
