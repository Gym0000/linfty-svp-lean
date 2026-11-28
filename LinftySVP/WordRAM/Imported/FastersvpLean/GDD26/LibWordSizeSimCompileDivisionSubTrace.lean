import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileReadPair
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionSubSetup
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionSubLoop
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionSubFinish

/-! One execution witness for setup, every digit round, and canonicalization. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_normalizeFrame_sub_arith (f n : ℕ) : normalizeFrame 22 ⊆ divisionArithFrame f n := by
  intro a ha
  simp only [normalizeFrame, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> exact divisionArithFrame_register _ _ _ (by decide)

theorem division_sub_trace (w p q B vp vq f : ℕ) (s : Bool) (C : Program)
    (hc : CallCodeAt C p ((addSub s 21 1 22).code p q)) (xs ys : List Bool) (M : Memory)
    (hp : M (ar (ptr 21)) = vp) (hn : M (ar (len 21)) = xs.length) (hd : DigitsAt 1 xs vp M)
    (hqp : M (ar (ptr 1)) = vq) (hqn : M (ar (len 1)) = ys.length) (hqd : DigitsAt 1 ys vq M)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f)
    (hf : M (ar 112) = f) (h2 : M (ar 137) = 2) (ho : M oneReg = 1)
    (hw : f + (max xs.length ys.length + 1) < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + (max xs.length ys.length + 1)) ≤ B) :
    let n := max xs.length ys.length + 1
    ∃ nt N, nt ≤ 47 * n + 38 ∧ Trace w C B (divisionArithFrame f n) p M nt q N ∧
      N (ar (ptr 22)) = f ∧ N (ar (len 22)) = (arithResult s xs ys n).length ∧
      N (ar 112) = f + n ∧ DigitsAt 1 (arithResult s xs ys n) f N := by
  let n := max xs.length ys.length + 1
  let tail := loop (less 313 311 310) (divisionArithBody s) (ar 313) ⋙ divisionArithFinish s
  have hc' : CallCodeAt C p ((divisionArithSetup ⋙ tail).code p q) := by
    simpa only [addSub, divisionArithSetup, tail, divisionArithBody, digitStep, divisionArithFinish,
      Block.seq, List.append_assoc, Nat.add_assoc] using hc
  obtain ⟨R, ht0, hRdata, hRn, hRf, hRi, hRc⟩ := division_arith_setup_trace w p _ B vp vq f C
    (Block.codeAt_left hc') xs ys M hp hn hd hqp hqn hqd hx hy hf h2 ho hw hm hB
  have hc1 := Block.codeAt_right (a := divisionArithSetup) hc'
  obtain ⟨nl, S, hnl, ht1, hSc, hSd⟩ := division_arith_loop_trace w _ _ B vp vq f n s C
    (Block.codeAt_left hc1) xs ys hx hy hw hw4 hB ha n 0 R (by omega) hRdata hRi hRc
    (by intro i hi; simp [arithDigits] at hi) (ht0.bound hm)
  have hSdata := hRdata.frame hx hy ht1.outside
  have hSn : S (ar (len 22)) = n :=
    (ht1.outside _ (arithLoopFrame_off_register (by decide))).trans hRn
  have hSf : S (ar 112) = f + n :=
    (ht1.outside _ (arithLoopFrame_off_register (by decide))).trans hRf
  obtain ⟨nf, N, hnf, ht2, hNp, hNn, hNd⟩ := division_arith_finish_trace w _ q B f n s C
    (Block.codeAt_right (a := loop (less 313 311 310) (divisionArithBody s) (ar 313)) hc1) xs ys S
    hSdata.outPtr hSn hSc hSd hSdata.one hw (ht1.bound (ht0.bound hm)) hB
  refine ⟨19 + nl + nf, N, by omega,
    (ht0.trans (ht1.weaken (divisionArithLoopFrame_sub f n))).trans (ht2.weaken (division_normalizeFrame_sub_arith f n)),
    hNp, hNn, ?_, hNd⟩
  exact (ht2.outside _ (normalizeFrame_off_register (by decide))).trans hSf

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
