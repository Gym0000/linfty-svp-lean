import LinftySVP.Geometry.Basic

/-! # The one dimensional tent bound

This file proves the finite separated-set estimate and the exact integer mass
of the triangular weight (Lemma 4.3 of the paper).
-/

noncomputable section

open scoped BigOperators
open Finset

namespace LinftySVP.Geometry

/-- The mass of the tent on the integer lattice. -/
def tentMass (r : ℝ) : ℝ := ∑' k : ℤ, tent r k

@[simp] theorem tentMass_nonneg (r : ℝ) : 0 ≤ tentMass r :=
  tsum_nonneg (fun _ => tent_nonneg _ _)

private theorem tent_int_eq_zero_outside (r : ℝ) {k : ℤ}
    (hk : k ∉ Finset.Icc (-⌈|r|⌉) ⌈|r|⌉) : tent r k = 0 := by
  apply tent_eq_zero_of_le_abs
  have hr : r ≤ (⌈|r|⌉ : ℤ) := (le_abs_self r).trans (Int.le_ceil _)
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  rcases hk with hk | hk
  · have : (k : ℝ) < -(⌈|r|⌉ : ℤ) := by exact_mod_cast hk
    have := neg_le_abs (k : ℝ)
    linarith
  · have : (⌈|r|⌉ : ℤ) < (k : ℝ) := by exact_mod_cast hk
    exact hr.trans (this.le.trans (le_abs_self _))

/-- The integer tent sum is a genuine finite, hence summable, series. -/
theorem tent_summable (r : ℝ) : Summable (fun k : ℤ => tent r k) := by
  exact summable_of_ne_finset_zero (s := Finset.Icc (-⌈|r|⌉) ⌈|r|⌉)
    (fun k hk => tent_int_eq_zero_outside r hk)

private theorem sum_range_sub_cast (r : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (r - (k : ℝ)) =
      (m + 1) * r - (m : ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem tentMass_eq_of_floor {r : ℝ} {m : ℕ} (hm : (m : ℝ) ≤ r)
    (hm' : r < m + 1) :
    tentMass r = (2 * m + 1) * r - (m : ℝ) * (m + 1) := by
  have hzero : ∀ k : ℕ, k ∉ Finset.range (m + 1) → tent r k = 0 := by
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    apply tent_eq_zero_of_le_abs
    rw [abs_of_nonneg (Nat.cast_nonneg k)]
    have : (m + 1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnat : (∑' k : ℕ, tent r k) =
      (m + 1) * r - (m : ℝ) * (m + 1) / 2 := by
    rw [tsum_eq_sum hzero]
    convert sum_range_sub_cast r m using 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m := by simpa using Finset.mem_range.mp hk
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk'
    have hkr : (k : ℝ) ≤ r := hkm.trans hm
    simp [tent, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
      max_eq_left (sub_nonneg.mpr hkr)]
  have hsum := tsum_nat_add_neg (tent_summable r)
  have hnatSum : Summable (fun k : ℕ => tent r (k : ℝ)) :=
    summable_of_ne_finset_zero hzero
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_zero, tent_neg] at hsum
  rw [hnatSum.tsum_add hnatSum, hnat, tent, abs_zero,
    sub_zero, max_eq_left (le_trans (Nat.cast_nonneg m) hm)] at hsum
  unfold tentMass
  linarith

/-- Exact mass, with the fractional part displayed as in the paper. -/
theorem tentMass_eq (r : ℝ) (hr : 0 ≤ r) :
    tentMass r = r ^ 2 + (r - (⌊r⌋₊ : ℝ)) * (1 - (r - (⌊r⌋₊ : ℝ))) := by
  rw [tentMass_eq_of_floor (Nat.floor_le hr) (Nat.lt_floor_add_one r)]
  ring

private theorem separated_sub_index_monotone {k : ℕ} (f : Fin k → ℝ)
    (hf : StrictMono f) (hs : ∀ i j, i ≠ j → 1 ≤ |f i - f j|) :
    Monotone (fun i => f i - (i : ℕ)) := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ k =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hdist := hs i.succ i.castSucc (ne_of_gt (Fin.castSucc_lt_succ (i := i)))
    rw [abs_of_pos (sub_pos.mpr (hf (Fin.castSucc_lt_succ (i := i))))] at hdist
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith

private theorem abs_sum_even {j : ℕ} (f : Fin (j + j) → ℝ)
    (hmono : Monotone (fun i => f i - (i : ℕ))) :
    (j : ℝ) ^ 2 ≤ ∑ i, |f i| := by
  have hpair : ∀ i : Fin j, (j : ℝ) ≤ |f (i.castAdd j)| + |f (i.natAdd j)| := by
    intro i
    have hij : i.castAdd j ≤ i.natAdd j := by simp [Fin.le_iff_val_le_val]
    have hh := hmono hij
    simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add] at hh
    have hl := neg_le_abs (f (i.castAdd j))
    have hu := le_abs_self (f (i.natAdd j))
    linarith
  calc
    (j : ℝ) ^ 2 = ∑ _i : Fin j, (j : ℝ) := by simp [pow_two]
    _ ≤ ∑ i : Fin j, (|f (i.castAdd j)| + |f (i.natAdd j)|) :=
      Finset.sum_le_sum (fun i _ => hpair i)
    _ = ∑ i, |f i| := by rw [Finset.sum_add_distrib, Fin.sum_univ_add]

private theorem abs_sum_odd {j : ℕ} (f : Fin (j + (j + 1)) → ℝ)
    (hmono : Monotone (fun i => f i - (i : ℕ))) :
    (j : ℝ) * (j + 1) ≤ ∑ i, |f i| := by
  have hpair : ∀ i : Fin j,
      (j + 1 : ℝ) ≤ |f (i.castAdd (j + 1))| + |f (i.succ.natAdd j)| := by
    intro i
    have hij : i.castAdd (j + 1) ≤ i.succ.natAdd j := by
      simp [Fin.le_iff_val_le_val]; omega
    have hh := hmono hij
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hh
    have hl := neg_le_abs (f (i.castAdd (j + 1)))
    have hu := le_abs_self (f (i.succ.natAdd j))
    linarith
  calc
    (j : ℝ) * (j + 1) = ∑ _i : Fin j, (j + 1 : ℝ) := by simp [mul_add]
    _ ≤ ∑ i : Fin j, (|f (i.castAdd (j + 1))| + |f (i.succ.natAdd j)|) :=
      Finset.sum_le_sum (fun i _ => hpair i)
    _ ≤ ∑ i, |f i| := by
      rw [Finset.sum_add_distrib, Fin.sum_univ_add, Fin.sum_univ_succ]
      have := abs_nonneg (f ((0 : Fin (j + 1)).natAdd j))
      linarith

private theorem odd_tent_bound (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    (2 * j + 1) * r - (j : ℝ) * (j + 1) ≤ tentMass r := by
  let m := ⌊r⌋₊
  have hm : (m : ℝ) ≤ r := Nat.floor_le hr
  have hm' : r < m + 1 := Nat.lt_floor_add_one r
  rw [tentMass_eq_of_floor hm hm']
  rcases lt_trichotomy j m with h | h | h
  · have hjm : (j + 1 : ℝ) ≤ m := by exact_mod_cast h
    have h₂ := mul_nonneg (show (0 : ℝ) ≤ m - j by linarith)
      (show (0 : ℝ) ≤ m + 1 - r by linarith)
    nlinarith
  · subst j
    rfl
  · have hmj : (m + 1 : ℝ) ≤ j := by exact_mod_cast h
    nlinarith

private theorem even_tent_bound (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    (2 * j : ℝ) * r - (j : ℝ) ^ 2 ≤ tentMass r := by
  have hu' : 0 ≤ 1 - (r - (⌊r⌋₊ : ℝ)) := by
    have := Nat.lt_floor_add_one r
    linarith
  have := mul_nonneg (sub_nonneg.mpr (Nat.floor_le hr)) hu'
  rw [tentMass_eq r hr]
  nlinarith [sq_nonneg (r - j)]

private theorem tent_sum_le_of_abs_le (P : Finset ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hP : OneSeparated P) (hpos : ∀ x ∈ P, |x| ≤ r) :
    ∑ x ∈ P, tent r x ≤ tentMass r := by
  classical
  have hsum (k : ℕ) (hcard : P.card = k) :
      ∑ x ∈ P, tent r x = (k : ℝ) * r -
        ∑ i : Fin k, |P.orderEmbOfFin hcard i| := by
    have heq : (∑ i : Fin k, tent r (P.orderEmbOfFin hcard i)) =
        ∑ x ∈ P, tent r x := by
      calc
        _ = ∑ x ∈ Finset.univ.map (P.orderEmbOfFin hcard).toEmbedding, tent r x :=
          (Finset.sum_map Finset.univ (P.orderEmbOfFin hcard).toEmbedding (tent r)).symm
        _ = _ := by rw [Finset.map_orderEmbOfFin_univ]
    rw [← heq]
    calc
      _ = ∑ i : Fin k, (r - |P.orderEmbOfFin hcard i|) := by
        apply Finset.sum_congr rfl
        intro i _
        apply max_eq_left
        exact sub_nonneg.mpr (hpos _ (Finset.orderEmbOfFin_mem P hcard i))
      _ = _ := by rw [Finset.sum_sub_distrib]; simp
  have hord (k : ℕ) (hcard : P.card = k) :
      Monotone (fun i : Fin k => P.orderEmbOfFin hcard i - (i : ℕ)) := by
    apply separated_sub_index_monotone _ (P.orderEmbOfFin hcard).strictMono
    intro i j hij
    apply hP (Finset.orderEmbOfFin_mem P hcard i) (Finset.orderEmbOfFin_mem P hcard j)
    exact fun h => hij ((P.orderEmbOfFin hcard).injective h)
  let j := P.card / 2
  rcases Nat.mod_two_eq_zero_or_one P.card with he | ho
  · have hcard : P.card = j + j := by omega
    rw [hsum _ hcard]
    have h₁ := abs_sum_even (P.orderEmbOfFin hcard) (hord _ hcard)
    have h₂ := even_tent_bound r hr j
    push_cast
    nlinarith
  · have hcard : P.card = j + (j + 1) := by omega
    rw [hsum _ hcard]
    have h₁ := abs_sum_odd (P.orderEmbOfFin hcard) (hord _ hcard)
    have h₂ := odd_tent_bound r hr j
    push_cast
    nlinarith

/-- A separated finite set has no more tent mass than the integer lattice.

The proof orders the points with nonzero weight. For an even number `2j`
of points, matching the lower and upper halves gives absolute-value sum at
least `j²`; for `2j+1` points it gives at least `j(j+1)`.
-/
theorem tent_sum_le (P : Finset ℝ) {r : ℝ} (hr : 0 ≤ r) (hP : OneSeparated P) :
    ∑ x ∈ P, tent r x ≤ tentMass r := by
  classical
  have heq : ∑ x ∈ P.filter (fun x => |x| ≤ r), tent r x = ∑ x ∈ P, tent r x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hx'
    apply tent_eq_zero_of_le_abs
    have : ¬ |x| ≤ r := by simpa [hx] using hx'
    exact (lt_of_not_ge this).le
  rw [← heq]
  apply tent_sum_le_of_abs_le _ hr
  · exact hP.mono (Finset.filter_subset _ _)
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

/-- The scalar constant used by the cube packing corollary. -/
theorem tentMass_le_nine_eighths {r : ℝ} (hr : 8 / 9 ≤ r) :
    tentMass r ≤ (9 / 8 : ℝ) * r ^ 2 := by
  have hr0 : 0 ≤ r := by linarith
  rw [tentMass_eq r hr0]
  by_cases hm : ⌊r⌋₊ = 0
  · simp only [hm, Nat.cast_zero, sub_zero]
    nlinarith [mul_nonneg hr0 (show 0 ≤ r - 8 / 9 by linarith)]
  · have hm1 : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hsq := sq_nonneg (3 * (r - (⌊r⌋₊ : ℝ)) - 1)
    nlinarith

end LinftySVP.Geometry
