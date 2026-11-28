import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace LinftySVP.Layered.Main.C5

/-- Scalar estimate for Theorem 3.2 at exact block oracle and slack one.
The hypotheses on `γk` and `γq` are the Euclidean Hermite bounds. -/
theorem slide_factor_le (d : ℕ) (hd : 64 ≤ d) (γk γq : ℝ)
    (hk : γk ≤ (⌈(2 * (d : ℚ)) / 3⌉₊ : ℕ))
    (hq : γq ≤ (d - ⌈(2 * (d : ℚ)) / 3⌉₊ : ℕ)) (hq0 : 0 ≤ γq) :
    let k := ⌈(2 * (d : ℚ)) / 3⌉₊
    let q := d - k
    2 * Real.sqrt γk * (4 * γq) ^ (((q : ℝ) + 1) / (q - 1 : ℝ) * (q / (2 * k))) ≤ 2 * d := by
  let k := ⌈(2 * (d : ℚ)) / 3⌉₊
  let q := d - k
  change 2 * Real.sqrt γk * (4 * γq) ^ (((q : ℝ) + 1) / (q - 1 : ℝ) * (q / (2 * k))) ≤ 2 * d
  have hk₁ : 2 * (d : ℚ) / 3 ≤ k := Nat.le_ceil _
  have hk₂ : (k : ℚ) < 2 * (d : ℚ) / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₁ : 2 * d ≤ 3 * k := by exact_mod_cast (by linarith : 2 * (d : ℚ) ≤ 3 * k)
  have h₂ : 3 * k < 2 * d + 3 := by exact_mod_cast (by linarith : 3 * (k : ℚ) < 2 * d + 3)
  have hq₁ : 5 ≤ q := by dsimp [q]; omega
  have hq₂ : 2 * q ≤ k := by dsimp [q]; omega
  have hkd : k ≤ d := by omega
  have hqd : q ≤ d := Nat.sub_le _ _
  have hr₁ : (5 : ℝ) ≤ q := by exact_mod_cast hq₁
  have hr₂ : 2 * (q : ℝ) ≤ k := by exact_mod_cast hq₂
  change γq ≤ (q : ℝ) at hq
  change γk ≤ (k : ℝ) at hk
  have hqdR : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hqd
  have hkdR : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
  have hposq : 0 < (q : ℝ) - 1 := by linarith
  have hkr : (0 : ℝ) < k := by linarith
  have h64 : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hfac₁ : ((q : ℝ) + 1) / (q - 1 : ℝ) ≤ 3 / 2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have hfac₂ : (q : ℝ) / (2 * k) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  let e := ((q : ℝ) + 1) / (q - 1 : ℝ) * (q / (2 * k))
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have he : e ≤ 3 / 8 := by
    calc
      _ ≤ (3 / 2 : ℝ) * (1 / 4) := mul_le_mul hfac₁ hfac₂ (by positivity) (by positivity)
      _ = _ := by norm_num
  have hbase : 4 * γq ≤ 4 * (d : ℝ) := by gcongr; exact hq.trans hqdR
  have hpow := (Real.rpow_le_rpow (by positivity) hbase he0).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) he)
  have hconst : (4 : ℝ) ^ (3 / 8 : ℝ) ≤ (d : ℝ) ^ (1 / 8 : ℝ) := by
    calc
      _ = ((4 : ℝ) ^ (3 : ℕ)) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast (4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  have hs := Real.sqrt_le_sqrt (hk.trans hkdR)
  change 2 * Real.sqrt γk * (4 * γq) ^ e ≤ 2 * (d : ℝ)
  calc
    _ ≤ 2 * Real.sqrt (d : ℝ) * (4 * d) ^ (3 / 8 : ℝ) := by gcongr
    _ = 2 * (d : ℝ) ^ (1 / 2 : ℝ) * ((4 : ℝ) ^ (3 / 8 : ℝ) * d ^ (3 / 8 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ 2 * (d : ℝ) ^ (1 / 2 : ℝ) * (d ^ (1 / 8 : ℝ) * d ^ (3 / 8 : ℝ)) := by gcongr
    _ = _ := by
      rw [← mul_assoc, mul_assoc 2, ← Real.rpow_add (by linarith), mul_assoc 2,
        ← Real.rpow_add (by linarith)]
      norm_num

end LinftySVP.Layered.Main.C5
