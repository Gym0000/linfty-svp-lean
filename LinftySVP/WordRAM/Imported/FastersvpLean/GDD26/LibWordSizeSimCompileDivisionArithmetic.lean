import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionZero

/-! Both divisor branches supply the same charged binary-arithmetic interface. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem division_arithmetic_trace (remainder : Bool) :
    LongArithmeticTrace (if remainder then .mod else .div) := by
  intro w p q B vx vy f width C hc xs ys M hcx hcy hp hn hd hyp hyn hyd hx hy hf hwidth h2 ho hw hw4 hm hB ha
  dsimp only
  let n := xs.length + ys.length + 1
  have hcode : CallCodeAt C p ((quotientRemainder remainder 0 1 2).code p q) := by cases remainder <;> exact hc
  have hlen : (divisionResult remainder xs ys).length ≤ n := by
    cases remainder
    · change (bitsToNat xs / bitsToNat ys).bits.length ≤ n
      rw [← (divModDigits_canonical xs ys).1]
      exact (divModDigits_quotient_length xs ys).trans (by dsimp [n]; omega)
    · change (bitsToNat xs % bitsToNat ys).bits.length ≤ n
      rw [← (divModDigits_canonical xs ys).2]
      exact (divModDigits_remainder_length xs ys).trans (by dsimp [n]; omega)
  have hcanon : normalizeDigits (divisionResult remainder xs ys) = divisionResult remainder xs ys := by
    simp [divisionResult, normalizeDigits_eq_bits, bitsToNat_bits]
  by_cases hzero : bitsToNat ys = 0
  · have hyzero : ys = [] := by rw [← hcy, normalizeDigits_eq_bits, hzero]; rfl
    subst ys
    obtain ⟨nt, N, v, hnt, ht, hNp, hNn, hNf, hNd, hspan⟩ := division_zero_trace remainder w p q B f vx C hcode xs M
      hp hn hd (by simpa using hyn) hf ho hx (by omega) hm hB (by omega)
    have he : (if remainder then xs else []) = divisionResult remainder xs [] := by
      cases remainder
      · simp [divisionResult, bitsToNat]
      · simpa [divisionResult, bitsToNat] using hcx.symm.trans (normalizeDigits_eq_bits xs)
    rw [he] at hNn hNd hspan
    rw [← division_result_correct remainder width xs []]
    refine ⟨nt, N, v, by omega,
      ht.weaken ((arithFrame_length_mono (show 0 ≤ longAllocation n by omega)).trans Finset.subset_union_left),
      hNp, hNn, by rw [hNf], by rw [hNf]; omega, hNd, by rw [hNf]; exact hspan, hcanon, hlen⟩
  · have hypos : 0 < bitsToNat ys := by omega
    have hcYes : CallCodeAt C (p + 2) ((divisionSetup ⋙ divisionLoop ⋙
        (if remainder then assign 2 20 else normalize 2)).code (p + 2) q) := by
      simpa only [quotientRemainder, divisionSetup, divisionLoop, divisionBody, divisionTrialCode, divisionReduce,
        Block.seq, List.append_assoc, Nat.add_assoc] using Block.branch_yes_codeAt hcode
    obtain ⟨nt, N, v, hnt, ht, hNp, hNn, hlo, hhi, hNd, hv⟩ := division_positive_trace remainder w _ q B vx vy f C
      hcYes xs ys M hp hn hd hyp hyn hyd hx hy hf h2 ho hypos hw hw4 hm hB ha
    have hny : M (ar (len 1)) ≠ 0 := by rw [hyn]; intro he; have hyempty := List.length_eq_zero_iff.mp he; simp [hyempty, bitsToNat] at hypos
    rw [← division_result_correct remainder width xs ys]
    refine ⟨nt + 1, N, v, ?_, Block.branch_yes_trace hcode hny hm ht, hNp, hNn, hlo, hhi, hNd, hv, hcanon, hlen⟩
    change nt ≤ 128 * n ^ 3 + 38 at hnt
    change nt + 1 ≤ 256 * n ^ 3 + 256
    omega

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
