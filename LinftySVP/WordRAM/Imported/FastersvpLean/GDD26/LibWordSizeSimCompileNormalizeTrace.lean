import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileNormalizeProbe

/-! Finite normalization, including every discarded high zero and the exit. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem normalize_snoc_false (xs : List Bool) :
    normalizeDigits (xs ++ [false]) = normalizeDigits xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      change (match normalizeDigits (bs ++ [false]) with
        | [] => if b then [true] else [] | c :: cs => b :: c :: cs) = _
      rw [ih]; rfl

theorem normalize_snoc_true (xs : List Bool) :
    normalizeDigits (xs ++ [true]) = xs ++ [true] := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      change (match normalizeDigits (bs ++ [true]) with
        | [] => if b then [true] else [] | c :: cs => b :: c :: cs) = _
      rw [ih]; cases bs <;> rfl

theorem normalize_prefix (xs : List Bool) :
    normalizeDigits xs = xs.take (normalizeDigits xs).length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
      cases b with
      | false =>
          rw [normalize_snoc_false, List.take_append_of_le_length (normalizeDigits_length xs)]
          exact ih
      | true => rw [normalize_snoc_true, List.take_length]

theorem normalize_trace (w p q B slot vp : ℕ) (C : Program)
    (hc : CallCodeAt C p ((normalize slot).code p q)) (xs : List Bool) (M : Memory)
    (hslot : slot < 50) (hp : M (ar (ptr slot)) = vp)
    (hn : M (ar (len slot)) = xs.length) (hd : DigitsAt 1 xs vp M)
    (ho : M oneReg = 1) (hw : vp + xs.length < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 302 < B) :
    ∃ n N, n ≤ 14 * xs.length + 13 ∧
      Trace w C B (normalizeFrame slot) p M n q N ∧
      N (ar (len slot)) = (normalizeDigits xs).length := by
  induction xs using List.reverseRecOn generalizing M with
  | nil =>
      have ht := normalize_empty_trace w p q B slot C hc M hslot hn ho hm
        (by dsimp [ar, laneAddr] at hB ⊢; omega)
      refine ⟨7, _, by simp, ht.weaken (by simp [normalizeFrame]), ?_⟩
      have hne : len slot ≠ 300 := by dsimp [len]; omega
      simp [Finsupp.update_apply, ar_eq_ar, hne, hn, normalizeDigits]
  | append_singleton xs b ih =>
      have hct : CallCodeAt C p ((normalizeTest slot).code p (p + (normalizeTest slot).length)) :=
        Block.loop_test_codeAt hc
      have hlast : M (laneAddr 1 (vp + xs.length)) = digit b := by
        simpa using hd xs.length (by simp)
      obtain ⟨R, ht, hRtest, hRlen⟩ := normalize_probe_trace w p _ B slot vp xs.length b C hct M
        hslot hp (by simpa using hn) hlast ho (by simpa using hw) hm hB
      have hRo : R oneReg = 1 := (ht.outside _ (normalizeFrame_off_one slot)).trans ho
      have hRn : R (ar (len slot)) = xs.length + 1 := hRlen.trans (by simpa using hn)
      cases b with
      | true =>
          refine ⟨13, R, by simp, Block.loop_stop_trace hc ht hRtest hRo (ht.bound hm), ?_⟩
          simpa only [normalize_snoc_true, List.length_append, List.length_singleton] using hRn
      | false =>
          let S := R.update (ar (len slot)) xs.length
          have hb : ar (len slot) < B := by dsimp [len, ar, laneAddr] at hB ⊢; omega
          have hdect : Trace w C B (normalizeFrame slot)
              (p + (normalizeTest slot).length + 2) R 2 p S := by
            apply raw_single_trace w _ _ B C _ _ (Block.loop_body_codeAt hc) _ R S
              (by simp [Ordinary])
            · simp [Instr.exec, hRn, hRo, S]
            · exact usedCells_update_le _ _ _ _ (ht.bound hm) hb
            · exact outside_update _ _ _ _ (by simp [normalizeFrame])
            · simp [S, Finsupp.update_apply, one_ne_ar, hRo]
          have hrnd := Block.loop_round_trace hc ht (by simp [hRtest]) (ht.bound hm) hdect
          have hSp : S (ar (ptr slot)) = vp := by
            exact (hrnd.outside _ (normalizeFrame_off_register (by dsimp [ptr, len]; omega))).trans hp
          have hSd : DigitsAt 1 xs vp S := by
            intro i hi
            rw [hrnd.outside _ (normalizeFrame_off_lane slot 1 _ (by decide))]
            have hdi := hd i (show i < (xs ++ [false]).length by simp; omega)
            rw [List.getElem_append_left hi] at hdi
            exact hdi
          obtain ⟨n, N, hcost, htrace, hNn⟩ := ih S hSp (by simp [S]) hSd
            (by simp [S, Finsupp.update_apply, one_ne_ar, hRo]) (by simp at hw; omega)
            (hdect.bound (ht.bound hm))
          refine ⟨14 + n, N, by simp; omega, hrnd.trans htrace, ?_⟩
          simpa only [normalize_snoc_false] using hNn

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
