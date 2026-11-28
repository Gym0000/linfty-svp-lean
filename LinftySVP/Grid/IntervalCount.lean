import LinftySVP.Grid.Basic

/-! # Exact counts in half-open rational intervals and boxes

The finite sets enumerate integer indices between the ceilings of the scaled
endpoints. All endpoint and translation arithmetic is exact. In particular,
neither endpoint nor the translation has to belong to the grid.
-/

noncomputable section

namespace LinftySVP.Grid

/-- Integer indices of the grid points in `[a,b)`, for a positive step. -/
def intervalIndices (δ t a b : ℚ) : Finset ℤ :=
  Finset.Ico ⌈(a - t) / δ⌉ ⌈(b - t) / δ⌉

/-- A finite enumeration of `(t + δℤ) ∩ [a,b)`. -/
def intervalPoints (δ t a b : ℚ) : Finset ℚ :=
  (intervalIndices δ t a b).image (point δ t)

theorem mem_intervalIndices {δ t a b : ℚ} (hδ : 0 < δ) {k : ℤ} :
    k ∈ intervalIndices δ t a b ↔ point δ t k ∈ Set.Ico a b := by
  simp only [intervalIndices, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil,
    div_le_iff₀ hδ, lt_div_iff₀ hδ, Set.mem_Ico, point]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

@[simp] theorem mem_intervalPoints {δ t a b x : ℚ} (hδ : 0 < δ) :
    x ∈ intervalPoints δ t a b ↔
      x ∈ translatedGrid1 δ t ∧ x ∈ Set.Ico a b := by
  simp only [intervalPoints, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, rfl⟩, (mem_intervalIndices hδ).mp hk⟩
  · rintro ⟨⟨k, rfl⟩, hx⟩
    exact ⟨k, (mem_intervalIndices hδ).mpr hx, rfl⟩

theorem card_intervalPoints {δ : ℚ} (hδ : 0 < δ) (t a b : ℚ) :
    (intervalPoints δ t a b).card =
      (⌈(b - t) / δ⌉ - ⌈(a - t) / δ⌉).toNat := by
  rw [intervalPoints, Finset.card_image_of_injective _ (point_injective hδ.ne' t)]
  exact Int.card_Ico _ _

/-- A length of exactly `m` steps contains exactly `m` points in every translate. -/
theorem card_intervalPoints_aligned {δ : ℚ} (hδ : 0 < δ) (t a : ℚ) (m : ℕ) :
    (intervalPoints δ t a (a + m * δ)).card = m := by
  rw [card_intervalPoints hδ]
  have he : (a + (m : ℚ) * δ - t) / δ = (a - t) / δ + m := by
    field_simp
    ring
  rw [he, Int.ceil_add_natCast]
  simp

/-- The grid points common to two intervals of width `R` separated by `w`. -/
def overlapPoints (δ t a R w : ℚ) : Finset ℚ :=
  intervalPoints δ t a (a + R) ∩ intervalPoints δ t (a + w) (a + w + R)

private theorem intervalIndices_shift {δ : ℚ} (hδ : 0 < δ)
    (t a : ℚ) (m : ℕ) (k : ℤ) :
    intervalIndices δ t (a + δ * k) (a + δ * k + m * δ) =
      Finset.Ico (⌈(a - t) / δ⌉ + k) (⌈(a - t) / δ⌉ + k + m) := by
  have h₁ : (a + δ * k - t) / δ = (a - t) / δ + k := by
    field_simp
    ring
  have h₂ : (a + δ * k + m * δ - t) / δ = (a - t) / δ + k + m := by
    field_simp
    ring
  simp only [intervalIndices, h₁, h₂, Int.ceil_add_intCast, Int.ceil_add_natCast]

/-- Exact natural cardinality, including `|k| ≥ m` and `m = 0`. -/
theorem card_overlapPoints {δ : ℚ} (hδ : 0 < δ) (t a : ℚ) (m : ℕ) (k : ℤ) :
    (overlapPoints δ t a (m * δ) (δ * k)).card = m - k.natAbs := by
  unfold overlapPoints intervalPoints
  rw [← Finset.image_inter _ _ (point_injective hδ.ne' t),
    Finset.card_image_of_injective _ (point_injective hδ.ne' t)]
  have h₀ := intervalIndices_shift hδ t a m 0
  simp only [Int.cast_zero, mul_zero, add_zero] at h₀
  rw [h₀, intervalIndices_shift hδ t a m k, Finset.Ico_inter_Ico, Int.card_Ico]
  have he :
      min (⌈(a - t) / δ⌉ + (m : ℤ)) (⌈(a - t) / δ⌉ + k + m) -
        max ⌈(a - t) / δ⌉ (⌈(a - t) / δ⌉ + k) = (m : ℤ) - |k| := by
    rcases le_total 0 k with hk | hk
    · rw [abs_of_nonneg hk]
      omega
    · rw [abs_of_nonpos hk]
      omega
  rw [he, ← Int.natCast_natAbs]
  omega

private theorem cast_nat_sub_natAbs (m : ℕ) (k : ℤ) :
    ((m - k.natAbs : ℕ) : ℝ) = max ((m : ℝ) - |(k : ℝ)|) 0 := by
  by_cases h : k.natAbs ≤ m
  · have hr : (k.natAbs : ℝ) ≤ m := by exact_mod_cast h
    have hs : 0 ≤ (m : ℝ) - |(k : ℝ)| := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using sub_nonneg.mpr hr
    rw [Nat.cast_sub h, Nat.cast_natAbs, Int.cast_abs, max_eq_left hs]
  · have hm : m ≤ k.natAbs := by omega
    rw [Nat.sub_eq_zero_of_le hm, Nat.cast_zero, max_eq_right]
    have hr : (m : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hm
    simpa only [Nat.cast_natAbs, Int.cast_abs] using sub_nonpos.mpr hr

/-- The real tent formula; `R = mδ` and `w = δk` are explicit in the type. -/
theorem card_overlapPoints_real {δ : ℚ} (hδ : 0 < δ)
    (t a : ℚ) (m : ℕ) (k : ℤ) :
    ((overlapPoints δ t a (m * δ) (δ * k)).card : ℝ) =
      max ((m : ℝ) * (δ : ℝ) - |(δ : ℝ) * (k : ℝ)|) 0 / (δ : ℝ) := by
  rw [card_overlapPoints hδ, cast_nat_sub_natAbs]
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  rw [abs_mul, abs_of_pos hd]
  have he : (m : ℝ) * δ - δ * |(k : ℝ)| =
      ((m : ℝ) - |(k : ℝ)|) * δ := by ring
  have hm : max (((m : ℝ) - |(k : ℝ)|) * δ) 0 =
      max ((m : ℝ) - |(k : ℝ)|) 0 * δ := by
    simpa using (max_mul_of_nonneg ((m : ℝ) - |(k : ℝ)|) 0 hd.le).symm
  rw [he, hm, mul_div_cancel_right₀ _ hd.ne']

/-- Membership-based form for callers that have a grid displacement rather than its index. -/
theorem card_overlapPoints_real_of_mem {δ R w : ℚ} (hδ : 0 < δ)
    (t a : ℚ) (m : ℕ) (hR : R = m * δ) (hw : w ∈ grid1 δ) :
    ((overlapPoints δ t a R w).card : ℝ) =
      max ((R : ℝ) - |(w : ℝ)|) 0 / (δ : ℝ) := by
  obtain ⟨k, rfl⟩ := hw
  subst R
  simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
    card_overlapPoints_real hδ t a m k

/-- Product enumeration of a half-open rational box in an arbitrary grid translate. -/
def boxPoints {n : ℕ} (δ : ℚ) (t a b : Fin n → ℚ) : Finset (Fin n → ℚ) :=
  Fintype.piFinset (fun i => intervalPoints δ (t i) (a i) (b i))

@[simp] theorem mem_boxPoints {n : ℕ} {δ : ℚ} (hδ : 0 < δ)
    {t a b x : Fin n → ℚ} :
    x ∈ boxPoints δ t a b ↔
      x ∈ translatedGrid δ t ∧ ∀ i, x i ∈ Set.Ico (a i) (b i) := by
  simp only [boxPoints, Fintype.mem_piFinset, mem_intervalPoints hδ,
    mem_translatedGrid_iff, forall_and]

theorem card_boxPoints {n : ℕ} (δ : ℚ) (t a b : Fin n → ℚ) :
    (boxPoints δ t a b).card = ∏ i, (intervalPoints δ (t i) (a i) (b i)).card :=
  Fintype.card_piFinset _

theorem card_boxPoints_aligned {n : ℕ} {δ : ℚ} (hδ : 0 < δ)
    (t a : Fin n → ℚ) (m : Fin n → ℕ) :
    (boxPoints δ t a (fun i => a i + m i * δ)).card = ∏ i, m i := by
  simp only [card_boxPoints, card_intervalPoints_aligned hδ]

theorem card_boxPoints_uniform {n : ℕ} {δ : ℚ} (hδ : 0 < δ)
    (t a : Fin n → ℚ) (m : ℕ) :
    (boxPoints δ t a (fun i => a i + m * δ)).card = m ^ n := by
  simpa using card_boxPoints_aligned hδ t a (fun _ => m)

/-- Rectangular boxes, with each rational side length given explicitly as `mᵢδ`. -/
theorem card_boxPoints_real {n : ℕ} {δ : ℚ} (hδ : 0 < δ)
    (t a R : Fin n → ℚ) (m : Fin n → ℕ) (hR : ∀ i, R i = m i * δ) :
    ((boxPoints δ t a (fun i => a i + R i)).card : ℝ) =
      (∏ i, (R i : ℝ)) / (δ : ℝ) ^ n := by
  have he : (fun i => a i + R i) = (fun i => a i + m i * δ) := by
    funext i
    rw [hR i]
  rw [he, card_boxPoints_aligned hδ, Nat.cast_prod]
  have hprod : (∏ i, (R i : ℝ)) = (∏ i, (m i : ℝ)) * (δ : ℝ) ^ n := by
    simp only [hR, Rat.cast_mul, Rat.cast_natCast, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast hδ.ne'))]

theorem boxPoints_inter {n : ℕ} (δ : ℚ) (t a b c d : Fin n → ℚ) :
    boxPoints δ t a b ∩ boxPoints δ t c d =
      Fintype.piFinset (fun i => intervalPoints δ (t i) (a i) (b i) ∩
        intervalPoints δ (t i) (c i) (d i)) := by
  exact (Fintype.piFinset_inter _ _).symm

/-- Intersection of boxes of the same (possibly coordinate-dependent) side lengths. -/
def boxOverlapPoints {n : ℕ} (δ : ℚ) (t a R w : Fin n → ℚ) :
    Finset (Fin n → ℚ) :=
  boxPoints δ t a (fun i => a i + R i) ∩
    boxPoints δ t (fun i => a i + w i) (fun i => a i + w i + R i)

/-- Real product-of-tents formula, with the rational-grid membership hypothesis. -/
theorem card_boxOverlapPoints_real {n : ℕ} {δ : ℚ} (hδ : 0 < δ)
    (t a R w : Fin n → ℚ) (m : Fin n → ℕ)
    (hR : ∀ i, R i = m i * δ) (hw : w ∈ grid n δ) :
    ((boxOverlapPoints δ t a R w).card : ℝ) =
      (∏ i, max ((R i : ℝ) - |(w i : ℝ)|) 0) / (δ : ℝ) ^ n := by
  rw [boxOverlapPoints, boxPoints_inter, Fintype.card_piFinset, Nat.cast_prod]
  have he (i : Fin n) :
      ((intervalPoints δ (t i) (a i) (a i + R i) ∩
        intervalPoints δ (t i) (a i + w i) (a i + w i + R i)).card : ℝ) =
      max ((R i : ℝ) - |(w i : ℝ)|) 0 / (δ : ℝ) :=
    card_overlapPoints_real_of_mem hδ (t i) (a i) (m i) (hR i) (hw i)
  simp_rw [he]
  rw [Finset.prod_div_distrib]
  simp

theorem card_boxOverlapPoints_uniform_real {n : ℕ} {δ R : ℚ} (hδ : 0 < δ)
    (t a w : Fin n → ℚ) (m : ℕ) (hR : R = m * δ) (hw : w ∈ grid n δ) :
    ((boxOverlapPoints δ t a (fun _ => R) w).card : ℝ) =
      (∏ i, max ((R : ℝ) - |(w i : ℝ)|) 0) / (δ : ℝ) ^ n :=
  card_boxOverlapPoints_real hδ t a (fun _ => R) w (fun _ => m) (fun _ => hR) hw

end LinftySVP.Grid
