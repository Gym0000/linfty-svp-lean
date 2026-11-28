import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionDigits
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductDigits

/-! High-to-low quotient invariants for the physical restoring division loop. -/
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open FasterSVP.GDD26.Lib.Binary

theorem drop_value_step (xs : List Bool) (i : ℕ) :
    bitsToNat (xs.drop i) = 2 * bitsToNat (xs.drop (i + 1)) + digit (xs[i]?.getD false) := by
  by_cases hi : i < xs.length
  · rw [List.drop_eq_getElem_cons hi]
    simp [bitsToNat, List.getElem?_eq_getElem hi, digit, Nat.add_comm]
  · have he : xs.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
    have he' : xs.drop (i + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp [he, he', List.getElem?_eq_none (by omega : xs.length ≤ i), bitsToNat, digit]

theorem division_quotient_update (xs ys zs : List Bool) (i : ℕ) (hi : i < zs.length)
    (hzero : zs[i] = false)
    (hq : bitsToNat zs = 2 ^ (i + 1) * (bitsToNat (xs.drop (i + 1)) / bitsToNat ys))
    (hd : 0 < bitsToNat ys) :
    let trial := divisionTrial (bitsToNat (xs.drop (i + 1)) % bitsToNat ys) (xs[i]?.getD false)
    bitsToNat (zs.set i (decide (¬trial < bitsToNat ys))) =
      2 ^ i * (bitsToNat (xs.drop i) / bitsToNat ys) := by
  intro trial
  have hbalance := Nat.div_add_mod (bitsToNat (xs.drop (i + 1))) (bitsToNat ys)
  obtain ⟨hquot, _⟩ := division_digit_value (bitsToNat (xs.drop (i + 1)))
    (bitsToNat (xs.drop (i + 1)) / bitsToNat ys) (bitsToNat (xs.drop (i + 1)) % bitsToNat ys)
    (bitsToNat ys) (xs[i]?.getD false) hbalance.symm (Nat.mod_lt _ hd)
  rw [← drop_value_step] at hquot
  have hs := digit_array_set_balance zs i hi (decide (¬trial < bitsToNat ys))
  rw [hzero, show digit false = 0 from rfl, Nat.mul_zero, Nat.add_zero, hq] at hs
  rw [hquot, divisionQuotientStep]
  change _ = 2 ^ i * (2 * (bitsToNat (xs.drop (i + 1)) / bitsToNat ys) + if trial < bitsToNat ys then 0 else 1)
  have hb : digit (decide (¬trial < bitsToNat ys)) = (if trial < bitsToNat ys then 0 else 1) := by
    by_cases hl : trial < bitsToNat ys <;> simp [hl, digit]
  rw [hb, Nat.pow_succ] at hs
  nlinarith only [hs]

theorem division_remainder_update (xs : List Bool) (i d : ℕ) (hd : 0 < d) :
    divisionRemainderStep (bitsToNat (xs.drop (i + 1)) % d) d (xs[i]?.getD false) =
      bitsToNat (xs.drop i) % d := by
  have hp := (Nat.div_add_mod (bitsToNat (xs.drop (i + 1))) d).symm
  have h := (division_digit_value _ _ _ d (xs[i]?.getD false) hp (Nat.mod_lt _ hd)).2
  rw [← drop_value_step] at h
  exact h.symm

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
