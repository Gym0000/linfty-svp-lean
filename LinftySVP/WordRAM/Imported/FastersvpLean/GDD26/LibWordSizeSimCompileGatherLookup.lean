import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileNativeNumber
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileAddSubTrace

/-! Exact virtual addresses and complete log searches for one gathered bit. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem assign_trace (w p q B d s : ℕ) (C : Program)
    (hc : CallCodeAt C p ((assign d s).code p q)) (W : Finset ℕ) (M : Memory)
    (hp : ar (ptr d) ∈ W) (hn : ar (len d) ∈ W)
    (hbp : ar (ptr d) < B) (hbn : ar (len d) < B)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1) :
    Trace w C B W p M 4 q
      ((M.update (ar (ptr d)) (M (ar (ptr s)))).update (ar (len d)) (M (ar (len s)))) := by
  have ht0 := mov_trace w p (p + 2) B (ptr d) (ptr s) C (Block.codeAt_left hc) W M hp hbp hm ho
  have hne : len s ≠ ptr d := by dsimp [len, ptr]; omega
  have ht1 := mov_trace w (p + 2) q B (len d) (len s) C (Block.codeAt_right hc) W _ hn hbn
    (ht0.bound hm) (by simp [Finsupp.update_apply, one_ne_ar, ho])
  simpa only [Finsupp.update_apply, ar_eq_ar, hne, ↓reduceIte] using ht0.trans ht1

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
