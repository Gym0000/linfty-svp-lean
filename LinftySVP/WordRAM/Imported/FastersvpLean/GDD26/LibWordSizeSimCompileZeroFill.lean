import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileReadPair
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithmetic
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimValues
import FastersvpLean.GDD26.ComposeCopyProof
import FastersvpLean.GDD26.ComposeBase
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLiteral
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticSubtract
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize
import FastersvpLean.GDD26.EncodingLemmas
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDecode
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileAddSubTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileGather
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileAtomic

/-! The complete zero-fill loop shared by schoolbook multiplication and division. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def zeroFillFrame (vp n : ℕ) : Finset ℕ := {ar 315, ar 316, ar 317, ar 318} ∪
  (Finset.Ico vp (vp + n)).image (laneAddr 1)

theorem zeroFillFrame_off_register {vp n j : ℕ} (hj : j < 315 ∨ 318 < j) : ar j ∉ zeroFillFrame vp n := by
  refine Finset.notMem_union.mpr ⟨?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, ar_eq_ar, not_or]; omega
  · rintro h
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
    exact ar_ne_lane j 1 i (by decide) he.symm

theorem zeroFillFrame_off_one (vp n : ℕ) : oneReg ∉ zeroFillFrame vp n := by
  refine Finset.notMem_union.mpr ⟨by simp [one_ne_ar], ?_⟩
  rintro h
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
  dsimp [oneReg, laneAddr] at he; omega

theorem zeroFillFrame_data {vp n i : ℕ} (hi : i < n) : laneAddr 1 (vp + i) ∈ zeroFillFrame vp n :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨vp + i, Finset.mem_Ico.mpr (by omega), rfl⟩)

theorem zero_fill_loop_trace (w p q B slot vp n : ℕ) (hs : slot < 50) (C : Program)
    (hc : CallCodeAt C p ((loop (less 317 315 (len slot))
      (add 318 (ptr slot) 315 ⋙ store 318 1 316 ⋙ inc 315) (ar 317)).code p q))
    (hw : vp + n < 2 ^ w) (hnw : n < 2 ^ w) (hB : ar 318 < B) (ha : 3 * (vp + n) ≤ B) :
    ∀ m i M, i + m = n → M (ar (ptr slot)) = vp → M (ar (len slot)) = n → M (ar 315) = i →
      M (ar 316) = 0 → M oneReg = 1 → (∀ j < i, M (laneAddr 1 (vp + j)) = 0) → usedCells M ≤ B →
      ∃ N, Trace w C B (zeroFillFrame vp n) p M (9 * m + 4) q N ∧
        ∀ j < n, N (laneAddr 1 (vp + j)) = 0 := by
  intro m
  induction m with
  | zero =>
      intro i M him hp hn hi hz ho hbits hm
      have hin : i = n := by omega
      let R := M.update (ar 317) 0
      have ht : Trace w C B (zeroFillFrame vp n) p M 2 (p + 2) R := by
        simpa only [hi, hn, hin, lt_self_iff_false, ite_false, less_length, zeroFillFrame, R] using
          less_trace w p _ B 317 315 (len slot) C (Block.loop_test_codeAt hc) _ M
            (Finset.mem_union_left _ (by simp)) (by dsimp [ar, laneAddr] at hB ⊢; omega) hm ho
      refine ⟨R, Block.loop_stop_trace hc ht (by simp [R])
        (by simp [R, Finsupp.update_apply, one_ne_ar, ho]) (ht.bound hm), ?_⟩
      intro j hj
      simpa [R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hbits j (by omega)
  | succ m ih =>
      intro i M him hp hn hi hz ho hbits hm
      have hin : i < n := by omega
      let W := zeroFillFrame vp n
      let R := M.update (ar 317) 1
      have ht : Trace w C B W p M 2 (p + 2) R := by
        simpa only [hi, hn, ite_eq_left hin, less_length] using
          less_trace w p _ B 317 315 (len slot) C (Block.loop_test_codeAt hc) W M
            (Finset.mem_union_left _ (by simp)) (by dsimp [ar, laneAddr] at hB ⊢; omega) hm ho
      have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
      have hRi : R (ar 315) = i := by simp [R, Finsupp.update_apply, ar_eq_ar, hi]
      have hRp : R (ar (ptr slot)) = vp := by
        simp [R, Finsupp.update_apply, ar_eq_ar, show ptr slot ≠ 317 by dsimp [ptr]; omega, hp]
      have hc0 := Block.loop_body_codeAt hc
      let S := R.update (ar 318) (vp + i)
      have ht0 : Trace w C B W (p + 2 + 2) R 2 (p + 2 + 2 + 2) S := by
        simpa only [hRp, hRi, less_length, add_length] using add_trace w _ _ B 318 (ptr slot) 315 C (Block.codeAt_left hc0) W R
          (Finset.mem_union_left _ (by simp)) hB (ht.bound hm) hRo (by rw [hRp, hRi]; omega)
      have hSo : S oneReg = 1 := by simp [S, Finsupp.update_apply, one_ne_ar, hRo]
      have hSz : S (ar 316) = 0 := by simp [S, R, Finsupp.update_apply, ar_eq_ar, hz]
      let T := S.update (laneAddr 1 (vp + i)) 0
      have ht1 : Trace w C B W (p + 2 + 2 + 2) S 2 (p + 2 + 2 + 2 + 2) T := by
        simpa only [show S (ar 318) = vp + i by simp [S], hSz, less_length, add_length, store_length] using store_trace w _ _ B 318 1 316 C
          (Block.codeAt_left (Block.codeAt_right hc0)) W S (by decide)
          (by simp [S]; exact zeroFillFrame_data hin) (by simp [S]; dsimp [laneAddr]; omega)
          (ht0.bound (ht.bound hm)) hSo
      have hTo : T oneReg = 1 := (ht1.outside _ (zeroFillFrame_off_one _ _)).trans hSo
      have hTi : T (ar 315) = i := by simp [T, S, Finsupp.update_apply, ar_ne_lane, ar_eq_ar, hRi]
      have ht2 := inc_trace w _ p B 315 C (Block.codeAt_right (Block.codeAt_right hc0)) W T
        (Finset.mem_union_left _ (by simp)) (by dsimp [ar, laneAddr] at hB ⊢; omega)
        (ht1.bound (ht0.bound (ht.bound hm))) hTo (by rw [hTi]; omega)
      let U := T.update (ar 315) (i + 1)
      have hUbits : ∀ j < i + 1, U (laneAddr 1 (vp + j)) = 0 := by
        intro j hj
        by_cases he : j = i
        · subst j; simp [U, T, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm]
        · have hne : laneAddr 1 (vp + j) ≠ laneAddr 1 (vp + i) := by dsimp [laneAddr]; omega
          simpa [U, T, S, R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm, hne] using hbits j (by omega)
      have hb := (ht0.trans ht1).trans ht2
      simp only [hTi] at hb
      obtain ⟨N, ht3, hNb⟩ := ih (i + 1) U (by omega)
        (by simp [U, T, S, R, Finsupp.update_apply, ar_ne_lane, ar_eq_ar,
          show ptr slot ≠ 315 by dsimp [ptr]; omega, show ptr slot ≠ 317 by dsimp [ptr]; omega,
          show ptr slot ≠ 318 by dsimp [ptr]; omega, hp])
        (by simp [U, T, S, R, Finsupp.update_apply, ar_ne_lane, ar_eq_ar,
          show len slot ≠ 315 by dsimp [len]; omega, show len slot ≠ 317 by dsimp [len]; omega,
          show len slot ≠ 318 by dsimp [len]; omega, hn])
        (by simp [U]) (by simp [U, T, S, R, Finsupp.update_apply, ar_ne_lane, ar_eq_ar, hz])
        ((hb.outside _ (zeroFillFrame_off_one _ _)).trans hRo) hUbits (hb.bound (ht.bound hm))
      refine ⟨N, ?_, hNb⟩
      convert (Block.loop_round_trace hc ht (by simp [R]) (ht.bound hm) hb).trans ht3 using 1 <;> first | rfl | omega

theorem zero_fill_trace (w p q B slot vp n : ℕ) (C : Program)
    (hc : CallCodeAt C p ((zeroFill slot).code p q)) (M : Memory) (hs : slot < 50)
    (hp : M (ar (ptr slot)) = vp) (hn : M (ar (len slot)) = n) (ho : M oneReg = 1)
    (hw : vp + n < 2 ^ w) (hnw : n < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 318 < B)
    (ha : 3 * (vp + n) ≤ B) :
    ∃ N, Trace w C B (zeroFillFrame vp n) p M (9 * n + 8) q N ∧
      DigitsAt 1 (List.replicate n false) vp N := by
  have hptr : ptr slot < 300 := by dsimp [ptr]; omega
  have hlen : len slot < 300 := by dsimp [len]; omega
  have ht0 := set_trace w p (p + 2) B 315 0 C (Block.codeAt_left hc) (zeroFillFrame vp n) M
    (Finset.mem_union_left _ (by simp)) (by dsimp [ar, laneAddr] at hB ⊢; omega) hm ho (by positivity)
  have hc1 := Block.codeAt_right hc
  have ht1 := set_trace w _ _ B 316 0 C (Block.codeAt_left hc1) (zeroFillFrame vp n) _
    (Finset.mem_union_left _ (by simp)) (by dsimp [ar, laneAddr] at hB ⊢; omega) (ht0.bound hm)
    (by simp [Finsupp.update_apply, one_ne_ar, ho]) (by positivity)
  obtain ⟨N, ht2, hNb⟩ := zero_fill_loop_trace w _ q B slot vp n hs C (Block.codeAt_right hc1) hw hnw hB ha n 0 _
    (by omega) (by simp [Finsupp.update_apply, ar_eq_ar, hp, show ptr slot ≠ 315 by omega, show ptr slot ≠ 316 by omega])
    (by simp [Finsupp.update_apply, ar_eq_ar, hn, show len slot ≠ 315 by omega, show len slot ≠ 316 by omega])
    (by simp [Finsupp.update_apply, ar_eq_ar]) (by simp)
    (by simp [Finsupp.update_apply, one_ne_ar, ho]) (by intro j hj; omega) (ht1.bound (ht0.bound hm))
  refine ⟨N, ?_, ?_⟩
  · convert (ht0.trans ht1).trans ht2 using 1 <;> omega
  · intro j hj
    have hj' : j < n := by simpa only [List.length_replicate] using hj
    simpa [List.getElem_replicate, digit] using hNb j hj'

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
