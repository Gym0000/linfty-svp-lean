import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLoop
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileRegister
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize

/-! The zero-length normalizer takes its exact terminating path. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary.Machine Block

theorem normalize_empty_trace (w p q B slot : ℕ) (C : Program)
    (hc : CallCodeAt C p ((normalize slot).code p q)) (M : Memory)
    (hslot : slot < 50) (hlen : M (ar (len slot)) = 0) (ho : M oneReg = 1)
    (hm : usedCells M ≤ B) (hB : ar 300 < B) :
    Trace w C B {ar 300} p M 7 q (M.update (ar 300) 0) := by
  let test := set 300 0 ⋙ branch (ar (len slot))
    (add 301 (ptr slot) (len slot) ⋙ dec 301 ⋙ load 302 301 1 ⋙
      raw [.lt (ar 300) (ar 302) oneReg] (by simp [Program.Deterministic]))
    (raw [] (by simp [Program.Deterministic]))
  let R := M.update (ar 300) 0
  have hct : CallCodeAt C p (test.code p (p + test.length)) := loop_test_codeAt hc
  have ht0 : Trace w C B {ar 300} p M 2 (p + 2) R :=
    set_trace w p _ B 300 0 C (Block.codeAt_left hct) _ M (by simp) hB hm ho (by positivity)
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
  have hRn : R (ar (len slot)) = 0 := by
    have hne : len slot ≠ 300 := by dsimp [len]; omega
    simp [R, Finsupp.update_apply, ar_eq_ar, hne, hlen]
  have hcb := Block.codeAt_right (a := set 300 0) hct
  have hce := Block.branch_no_codeAt hcb
  have hte := Block.jump_trace w _ (p + test.length) (p + test.length) B C hce
    ({ar 300} : Finset ℕ) R hRo (ht0.bound hm)
  have ht1 := Block.branch_no_trace hcb hRn hRo (ht0.bound hm) hte
  have htTest : Trace w C B {ar 300} p M 5 (p + test.length) R := ht0.trans ht1
  have hRzero : R (ar 300) = 0 := by simp [R]
  exact Block.loop_stop_trace hc htTest hRzero hRo (ht0.bound hm)

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
