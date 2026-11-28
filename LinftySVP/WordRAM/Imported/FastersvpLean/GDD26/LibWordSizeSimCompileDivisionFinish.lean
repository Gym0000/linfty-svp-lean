import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionFrame

/-! Canonical quotient or remainder from the same completed physical division. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def divisionResult (remainder : Bool) (xs ys : List Bool) : List Bool :=
  (if remainder then bitsToNat xs % bitsToNat ys else bitsToNat xs / bitsToNat ys).bits

theorem division_result_correct (remainder : Bool) (width : ℕ) (xs ys : List Bool) :
    divisionResult remainder xs ys = (if remainder then Sim.Arithmetic.mod else .div).eval width xs ys := by
  cases remainder
  · exact (divModDigits_canonical xs ys).1.symm
  · exact (divModDigits_canonical xs ys).2.symm

theorem division_finish_trace (remainder : Bool) (w p q B f n vr : ℕ) (C : Program)
    (hc : CallCodeAt C p ((if remainder then assign 2 20 else normalize 2).code p q))
    (xs ys qs rs : List Bool) (M : Memory)
    (hp : M (ar (ptr 2)) = f) (hn : M (ar (len 2)) = xs.length)
    (hq : qs.length = xs.length) (hqd : DigitsAt 1 qs f M)
    (hqv : bitsToNat qs = bitsToNat xs / bitsToNat ys)
    (hrp : M (ar (ptr 20)) = vr) (hrn : M (ar (len 20)) = rs.length) (hrd : DigitsAt 1 rs vr M)
    (hrc : normalizeDigits rs = rs) (hrv : bitsToNat rs = bitsToNat xs % bitsToNat ys)
    (hspan : vr + rs.length ≤ M (ar 112)) (hfront : f + xs.length ≤ M (ar 112))
    (hroom : M (ar 112) < 2 ^ w) (ho : M oneReg = 1) (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    ∃ nt N v, nt ≤ 14 * xs.length + 13 ∧ Trace w C B (longFrame f n) p M nt q N ∧
      N (ar (ptr 2)) = v ∧ N (ar (len 2)) = (divisionResult remainder xs ys).length ∧
      N (ar 112) = M (ar 112) ∧ DigitsAt 1 (divisionResult remainder xs ys) v N ∧
      v + (divisionResult remainder xs ys).length ≤ N (ar 112) := by
  cases remainder with
  | false =>
      have he : normalizeDigits qs = divisionResult false xs ys := by
        rw [normalizeDigits_eq_bits, hqv]; rfl
      obtain ⟨nt, N, hnt, ht, hNn⟩ := normalize_trace w p q B 2 f C hc qs M (by decide) hp (by rw [hq]; exact hn)
        hqd ho (by rw [hq]; omega) hm (digitScratch_bound hB (by omega))
      have hNf : N (ar 112) = M (ar 112) := ht.outside _ (normalizeFrame_off_register (by decide))
      have hNd : DigitsAt 1 (normalizeDigits qs) f N := by
        intro i hi
        rw [ht.outside _ (normalizeFrame_off_lane _ _ _ (by decide))]
        exact digits_normalize hqd i hi
      refine ⟨nt, N, f, by rw [hq] at hnt; exact hnt,
        ht.weaken ((normalizeFrame_sub_arith f (longAllocation n)).trans Finset.subset_union_left),
        (ht.outside _ (normalizeFrame_off_register (by decide))).trans hp, by simpa [he] using hNn,
        hNf, by simpa [he] using hNd, ?_⟩
      rw [← he, hNf]
      have hl := normalizeDigits_length qs
      omega
  | true =>
      have he : rs = divisionResult true xs ys := hrc.symm.trans (by rw [normalizeDigits_eq_bits, hrv]; rfl)
      have ht := assign_trace w p q B 2 20 C hc (longFrame f n) M
        (Finset.mem_union_left _ (arithFrame_register _ _ _ (by simp)))
        (Finset.mem_union_left _ (arithFrame_register _ _ _ (by simp)))
        (digitScratch_bound hB (by decide)) (digitScratch_bound hB (by decide)) hm ho
      rw [hrp, hrn] at ht
      let N := (M.update (ar (ptr 2)) vr).update (ar (len 2)) rs.length
      refine ⟨4, N, vr, by omega, ht, ?_, ?_, ?_, ?_, ?_⟩
      · simp [N, Finsupp.update_apply, ar_eq_ar, ptr, len]
      · simp [N, ← he]
      · simp [N, Finsupp.update_apply, ar_eq_ar, ptr, len]
      · rw [← he]
        intro i hi
        simpa [N, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm] using hrd i hi
      · simpa [N, Finsupp.update_apply, ar_eq_ar, ptr, len, ← he] using hspan

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
