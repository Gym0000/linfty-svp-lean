import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithDigits

/-! The restoring division digit invariant and its exact quotient/remainder. -/
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open FasterSVP.GDD26.Lib.Binary

def divisionTrial (r : ℕ) (b : Bool) : ℕ := 2 * r + digit b
def divisionQuotientStep (q r d : ℕ) (b : Bool) : ℕ := 2 * q + if divisionTrial r b < d then 0 else 1
def divisionRemainderStep (r d : ℕ) (b : Bool) : ℕ := if divisionTrial r b < d then divisionTrial r b else divisionTrial r b - d

theorem division_trial_bound (r d : ℕ) (b : Bool) (hr : r < d) : divisionTrial r b < 2 * d := by
  have hb := digit_le_one b
  dsimp [divisionTrial]; omega

theorem division_digit_balance (acc q r d : ℕ) (b : Bool)
    (hp : acc = d * q + r) (hr : r < d) :
    2 * acc + digit b = d * divisionQuotientStep q r d b + divisionRemainderStep r d b ∧
      divisionRemainderStep r d b < d := by
  have ht := division_trial_bound r d b hr
  by_cases hl : divisionTrial r b < d
  · simp only [divisionQuotientStep, divisionRemainderStep, hl, ite_true, Nat.add_zero]
    constructor
    · dsimp [divisionTrial]; nlinarith only [hp]
    · trivial
  · have hle : d ≤ divisionTrial r b := by omega
    simp only [divisionQuotientStep, divisionRemainderStep, hl, ite_false]
    constructor
    · have hs := Nat.sub_add_cancel hle
      dsimp [divisionTrial] at *; nlinarith only [hp, hs]
    · omega

theorem division_digit_value (acc q r d : ℕ) (b : Bool)
    (hp : acc = d * q + r) (hr : r < d) :
    (2 * acc + digit b) / d = divisionQuotientStep q r d b ∧
      (2 * acc + digit b) % d = divisionRemainderStep r d b := by
  obtain ⟨he, hb⟩ := division_digit_balance acc q r d b hp hr
  constructor
  · rw [he, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
  · rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
