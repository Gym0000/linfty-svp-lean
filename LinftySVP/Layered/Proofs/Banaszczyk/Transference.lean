import LinftySVP.Layered.Proofs.Banaszczyk.Tail
import LinftySVP.Layered.Proofs.Banaszczyk.Minima

/-!
# Banaszczyk's Euclidean transference bound at the last minimum

The Fourier lower bound used in Ban93 (2.2), equation (16), is needed only
on the `n` half-column translates. The two Gaussian tails force a point of
each translate inside the required ball. The mod-two columns witness the
rational infimum in Ban93 (2.1) at `i = n`.
-/

noncomputable section

namespace LinftySVP.Layered.Proofs.Banaszczyk

open FasterSVP.GDD26 (lambda1 lambdaN)
variable {n : ℕ}

/-- Ban93 (2.2), the mass comparison tested on a half-column translate. -/
theorem half_shift_hit (B : RationalBasis n) (hn : 2 ≤ n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (hgap : ∀ k ≠ 0, (3/4 : ℝ) * n ≤ (radius (Analysis.dualBasis B) 0 k / s⁻¹) ^ 2)
    (j : Fin n) : ∃ z, (radius B (halfShift j) z / s) ^ 2 < (1/3 : ℝ) * n := by
  classical
  let D := Analysis.dualBasis B
  let F := s ^ n / covolume B
  let q := 2 * Real.exp (-Real.pi * (3/4) * (1 - (2 : ℝ)⁻¹ ^ 2))
  let p := (4/3) * Real.exp (-Real.pi * (1/3) * (1 - (4/3 : ℝ)⁻¹ ^ 2))
  have hF : 0 ≤ F := div_nonneg (pow_nonneg hs.le _) (covolume_nonneg _)
  have hq : tail D s⁻¹ 0 (3/4) ≤ q ^ n * mass D s⁻¹ 0 :=
    gaussian_tail D (Analysis.dualBasis_det_ne_zero hB) (inv_pos.mpr hs) (a := 2) (by norm_num) 0
      (fun _ => ⟨le_rfl, zero_lt_one⟩) (3/4)
  have hdiff : mass B s 0 - mass B s (halfShift j) ≤ 2 * q ^ n * mass B s 0 := by
    calc
      _ ≤ F * (2 * tail D s⁻¹ 0 (3/4)) := mass_deficit B hB hs _ (halfShift_mem j) hgap
      _ ≤ F * (2 * (q ^ n * mass D s⁻¹ 0)) := by gcongr
      _ = _ := by rw [mass_origin_dual B hB hs]; dsimp only [D, F]; ring
  have hp := gaussian_tail B hB hs (a := 4/3) (by norm_num) (halfShift j) (halfShift_mem j) (1/3)
  by_contra! hmiss
  have hfull : tail B s (halfShift j) (1/3) = mass B s (halfShift j) := by
    unfold tail mass
    exact tsum_congr fun z => ite_eq_left (hmiss z)
  rw [hfull] at hp
  change mass B s (halfShift j) ≤ p ^ n * mass B s 0 at hp
  have hm : 0 < mass B s 0 := by
    have he := (summable_term B hB hs 0).le_tsum (0 : Fin n → ℤ)
      (fun z _ => (show 0 ≤ term B s 0 z from (Real.exp_pos _).le))
    exact zero_lt_one.trans_le ((term_origin B s) ▸ he)
  have hsmall : (2 * q ^ n + p ^ n) * mass B s 0 < 1 * mass B s 0 :=
    mul_lt_mul_of_pos_right (two_tail_budget hn) hm
  linarith only [hdiff, hp, hsmall]

/-- Ban93 (2.2), width chosen on the original rational basis by scaling just the Gaussian. -/
theorem matching_width (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) :
    ∃ s : ℝ, 0 < s ∧ s ^ 2 * d ^ 2 = (3/4 : ℝ) * n := by
  refine ⟨Real.sqrt (3 * n) / (2 * d), by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Ban93 (2.1) at `i=n`, rescaling the two cutoff radii back to the frozen Euclidean norms. -/
theorem short_parity_columns (B : RationalBasis n) (hn : 2 ≤ n) (hB : B.det ≠ 0)
    (j : Fin n) : ∃ z, FasterSVP.GDD26.norm (latticeMap B (parityColumn j z)) ≤
      (n : ℝ) / lambda1 (Analysis.dualBasis B) := by
  let D := Analysis.dualBasis B
  let d := lambda1 D
  have hD := Analysis.dualBasis_det_ne_zero hB
  have hd : 0 < d := lambda1_pos D (by omega) hD
  obtain ⟨s, hs, hscale⟩ := matching_width (n := n) (by omega) hd
  have hgap (k : Fin n → ℤ) (hk : k ≠ 0) :
      (3/4 : ℝ) * n ≤ (radius D 0 k / s⁻¹) ^ 2 := by
    rw [← hscale, div_inv_eq_mul, mul_pow, mul_comm (s ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hd.le (lambda1_le_radius D hD hk) 2) (sq_nonneg _)
  obtain ⟨z, hz⟩ := half_shift_hit B hn hB hs hgap j
  refine ⟨z, (le_div_iff₀ hd).mpr ?_⟩
  rw [parity_length]
  rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hs)] at hz
  have hsq : (2 * radius B (halfShift j) z * d) ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc
      _ = 4 * (radius B (halfShift j) z ^ 2) * d ^ 2 := by ring
      _ ≤ 4 * ((1/3 : ℝ) * n * s ^ 2) * d ^ 2 := by gcongr
      _ = _ := by linear_combination (4/3 * (n : ℝ)) * hscale
  exact (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hd.le)
    (Nat.cast_nonneg n)).mp hsq

end LinftySVP.Layered.Proofs.Banaszczyk

namespace LinftySVP.Layered.Proofs

/-- Frozen obligation. Banaszczyk (1993), Theorem (2.1), index `i = n`. -/
theorem euclideanTransference_holds : Literature.EuclideanTransference := by
  constructor
  intro n B hn hB
  by_cases h : n = 1
  · subst n
    simpa using Banaszczyk.rank_one B hB
  · have hn₂ : 2 ≤ n := by omega
    choose z hz using Banaszczyk.short_parity_columns B hn₂ hB
    have hd := Banaszczyk.lambda1_pos (Analysis.dualBasis B) hn (Analysis.dualBasis_det_ne_zero hB)
    apply (le_div_iff₀ hd).mp
    exact Banaszczyk.lambdaN_le_family B hn _ (fun j => ⟨Banaszczyk.parityColumn j (z j), rfl⟩)
      (Banaszczyk.parity_independent B hB z) hz

end LinftySVP.Layered.Proofs
