import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileReadPair
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithSetup
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithLoop
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithFinish

/-! One execution witness for setup, every digit round, and canonicalization. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem normalizeFrame_sub_arith (f n : ℕ) : normalizeFrame 2 ⊆ arithFrame f n := by
  intro a ha
  simp only [normalizeFrame, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> exact arithFrame_register _ _ _ (by decide)

theorem addSub_trace (w p q B vp vq f : ℕ) (s : Bool) (C : Program)
    (hc : CallCodeAt C p ((addSub s 0 1 2).code p q)) (xs ys : List Bool) (M : Memory)
    (hp : M (ar (ptr 0)) = vp) (hn : M (ar (len 0)) = xs.length) (hd : DigitsAt 1 xs vp M)
    (hqp : M (ar (ptr 1)) = vq) (hqn : M (ar (len 1)) = ys.length) (hqd : DigitsAt 1 ys vq M)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f)
    (hf : M (ar 112) = f) (h2 : M (ar 137) = 2) (ho : M oneReg = 1)
    (hw : f + (max xs.length ys.length + 1) < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + (max xs.length ys.length + 1)) ≤ B) :
    let n := max xs.length ys.length + 1
    ∃ nt N, nt ≤ 47 * n + 38 ∧ Trace w C B (arithFrame f n) p M nt q N ∧
      N (ar (ptr 2)) = f ∧ N (ar (len 2)) = (arithResult s xs ys n).length ∧
      N (ar 112) = f + n ∧ DigitsAt 1 (arithResult s xs ys n) f N := by
  let n := max xs.length ys.length + 1
  let tail := loop (less 313 311 310) (arithBody s) (ar 313) ⋙ arithFinish s
  have hc' : CallCodeAt C p ((arithSetup ⋙ tail).code p q) := by
    simpa only [addSub, arithSetup, tail, arithBody, digitStep, arithFinish,
      Block.seq, List.append_assoc, Nat.add_assoc] using hc
  obtain ⟨R, ht0, hRdata, hRn, hRf, hRi, hRc⟩ := arith_setup_trace w p _ B vp vq f C
    (Block.codeAt_left hc') xs ys M hp hn hd hqp hqn hqd hx hy hf h2 ho hw hm hB
  have hc1 := Block.codeAt_right (a := arithSetup) hc'
  obtain ⟨nl, S, hnl, ht1, hSc, hSd⟩ := arith_loop_trace w _ _ B vp vq f n s C
    (Block.codeAt_left hc1) xs ys hx hy hw hw4 hB ha n 0 R (by omega) hRdata hRi hRc
    (by intro i hi; simp [arithDigits] at hi) (ht0.bound hm)
  have hSdata := hRdata.frame hx hy ht1.outside
  have hSn : S (ar (len 2)) = n :=
    (ht1.outside _ (arithLoopFrame_off_register (by decide))).trans hRn
  have hSf : S (ar 112) = f + n :=
    (ht1.outside _ (arithLoopFrame_off_register (by decide))).trans hRf
  obtain ⟨nf, N, hnf, ht2, hNp, hNn, hNd⟩ := arith_finish_trace w _ q B f n s C
    (Block.codeAt_right (a := loop (less 313 311 310) (arithBody s) (ar 313)) hc1) xs ys S
    hSdata.outPtr hSn hSc hSd hSdata.one hw (ht1.bound (ht0.bound hm)) hB
  refine ⟨19 + nl + nf, N, by omega,
    (ht0.trans (ht1.weaken (arithLoopFrame_sub f n))).trans (ht2.weaken (normalizeFrame_sub_arith f n)),
    hNp, hNn, ?_, hNd⟩
  exact (ht2.outside _ (normalizeFrame_off_register (by decide))).trans hSf

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
