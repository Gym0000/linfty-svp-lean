import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithFinish
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSliceNonempty
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionSubFrame

/-! Canonical output after the final borrow test and normalization. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionArithFinish (s : Bool) : Block :=
  if s then branch (ar 312) (set (len 22) 0) (normalize 22) else normalize 22

theorem division_arith_finish_trace (w p q B f n : ℕ) (s : Bool) (C : Program)
    (hc : CallCodeAt C p ((divisionArithFinish s).code p q)) (xs ys : List Bool) (M : Memory)
    (hp : M (ar (ptr 22)) = f) (hn : M (ar (len 22)) = n)
    (hcarry : M (ar 312) = (arithDigits s xs ys n).2)
    (hd : DigitsAt 1 (arithDigits s xs ys n).1 f M) (ho : M oneReg = 1)
    (hw : f + n < 2 ^ w) (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    ∃ nt N, nt ≤ 14 * n + 15 ∧ Trace w C B (normalizeFrame 22) p M nt q N ∧
      N (ar (ptr 22)) = f ∧ N (ar (len 22)) = (arithResult s xs ys n).length ∧
      DigitsAt 1 (arithResult s xs ys n) f N := by
  have hnorm {p : ℕ} (hc : CallCodeAt C p ((normalize 22).code p q)) :
      ∃ nt N, nt ≤ 14 * n + 13 ∧ Trace w C B (normalizeFrame 22) p M nt q N ∧
        N (ar (ptr 22)) = f ∧ N (ar (len 22)) = (normalizeDigits (arithDigits s xs ys n).1).length ∧
        DigitsAt 1 (normalizeDigits (arithDigits s xs ys n).1) f N := by
    obtain ⟨nt, N, hnt, ht, hNn⟩ := normalize_trace w p q B 22 f C hc (arithDigits s xs ys n).1 M
      (by decide) hp (by rw [arithDigits_length]; exact hn) hd ho
      (by rw [arithDigits_length]; exact hw) hm (digitScratch_bound hB (by omega))
    refine ⟨nt, N, by rw [arithDigits_length] at hnt; exact hnt, ht,
      (ht.outside _ (normalizeFrame_off_register (by decide))).trans hp, hNn, ?_⟩
    intro i hi
    rw [ht.outside _ (normalizeFrame_off_lane 22 1 _ (by decide))]
    exact digits_normalize hd i hi
  cases s with
  | false =>
      obtain ⟨nt, N, hnt, ht, hNp, hNn, hNd⟩ := hnorm hc
      exact ⟨nt, N, by omega, ht, hNp, hNn, hNd⟩
  | true =>
      by_cases hc0 : (arithDigits true xs ys n).2 = 0
      · obtain ⟨nt, N, hnt, ht, hNp, hNn, hNd⟩ := hnorm (Block.branch_no_codeAt hc)
        refine ⟨nt + 2, N, by omega, Block.branch_no_trace hc (by rw [hcarry, hc0]) ho hm ht,
          hNp, ?_, ?_⟩
        all_goals simpa only [arithResult, hc0, ne_self_iff_false, decide_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte] using (by assumption)
      · have ht := set_trace w _ q B (len 22) 0 C (Block.branch_yes_codeAt hc) (normalizeFrame 22) M
          (by simp [normalizeFrame]) (digitScratch_bound hB (by decide)) hm ho (by positivity)
        refine ⟨3, _, by omega, Block.branch_yes_trace hc (by rw [hcarry]; exact hc0) hm ht, ?_, ?_, ?_⟩
        · simpa only [Finsupp.update_apply, ar_eq_ar, show ptr 22 ≠ len 22 by decide, ↓reduceIte] using hp
        · simp [arithResult, hc0]
        · simp only [arithResult, ne_eq, hc0, not_false_eq_true, decide_true, Bool.and_self,
            ↓reduceIte]; intro i hi; simp at hi

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
