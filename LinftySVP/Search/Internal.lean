import LinftySVP.Grid.IntervalCount
import LinftySVP.Moments.Merge

/-! # Three-category internal search: geometry and exact finite counts

This module concerns finite mathematical enumerations. It makes no RAM time or
space claim. The two threshold endpoints belong to the lower category; the
ambient grid box retains the project's half-open `[-R,R)` convention.
-/

noncomputable section

open scoped BigOperators Classical

namespace LinftySVP.Search.Internal

/-- Absolute-coordinate category, with both threshold endpoints closed below. -/
def category (R x : ℚ) : Fin 3 :=
  if |x| ≤ R / 3 then 0 else if |x| ≤ 2 * R / 3 then 1 else 2

@[simp] theorem category_eq_zero {R x : ℚ} :
    category R x = 0 ↔ |x| ≤ R / 3 := by
  unfold category
  split_ifs <;> simp_all

@[simp] theorem category_eq_two {R x : ℚ} (hR : 0 ≤ R) :
    category R x = 2 ↔ 2 * R / 3 < |x| := by
  unfold category
  split_ifs <;> simp_all
  linarith

/-- The coordinatewise relaxation used by the three-category query. -/
def Candidate {n : ℕ} (R : ℚ) (x y : Fin n → ℚ) : Prop :=
  ∀ i, (category R (x i)).val + (category R (y i)).val ≤ 2

theorem category_sum_le_two {R x y : ℚ} (hR : 0 ≤ R)
    (h : |x| + |y| ≤ R) :
    (category R x).val + (category R y).val ≤ 2 := by
  unfold category
  split_ifs <;> norm_num at * <;>
    linarith [abs_nonneg x, abs_nonneg y]

/-- Difference and midpoint tests imply the absolute-coordinate budget. -/
theorem abs_add_abs_le_of_legal {R S x y : ℚ} (hSR : S ≤ R)
    (hd : -S ≤ x - y ∧ x - y < S)
    (hm : -(R / 2) ≤ (x + y) / 2 ∧ (x + y) / 2 < R / 2) :
    |x| + |y| ≤ R := by
  rcases le_total 0 x with hx | hx <;>
    rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    linarith [hm.2]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    linarith [hd.2]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    linarith [hd.1]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    linarith [hm.1]

theorem legal_implies_candidate {n : ℕ} {R S : ℚ} (hR : 0 ≤ R)
    (hSR : S ≤ R) {x y : Fin n → ℚ}
    (hd : x - y ∈ cube S)
    (hm : (fun i => (x i + y i) / 2) ∈ midpointCube R) :
    Candidate R x y := by
  intro i
  exact category_sum_le_two hR (abs_add_abs_le_of_legal hSR (hd i) (hm i))

theorem gridAccept_implies_candidate {n : ℕ} {δ R S : ℚ}
    (hR : 0 ≤ R) (hSR : S ≤ R) {x y : Grid.grid n δ}
    (h : Moments.Merge.gridAccept R S x y) : Candidate R x.val y.val :=
  legal_implies_candidate hR hSR h.1 h.2

/-- A one-dimensional half-open grid box. -/
def points (δ R : ℚ) : Finset ℚ := Grid.intervalPoints δ 0 (-R) R

def categoryPoints (δ R : ℚ) (c : Fin 3) : Finset ℚ :=
  (points δ R).filter (fun x => category R x = c)

/-- An auxiliary closed grid interval; only used to prove exact counts. -/
def closedPoints (δ : ℚ) (m : ℕ) : Finset ℚ :=
  (Finset.Icc (-(m : ℤ)) (m : ℤ)).image (Grid.point δ 0)

theorem mem_closedPoints {δ : ℚ} (hδ : 0 < δ) (m : ℕ) (x : ℚ) :
    x ∈ closedPoints δ m ↔ x ∈ Grid.translatedGrid1 δ 0 ∧ |x| ≤ m * δ := by
  constructor
  · rintro hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hz
    refine ⟨⟨z, rfl⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> dsimp [Grid.point]
    · have hl : -(m : ℚ) ≤ z := by exact_mod_cast hz.1
      nlinarith
    · have hu : (z : ℚ) ≤ m := by exact_mod_cast hz.2
      nlinarith
  · rintro ⟨⟨z, rfl⟩, hx⟩
    refine Finset.mem_image.mpr ⟨z, ?_, rfl⟩
    rw [Finset.mem_Icc]
    have hl : -(m : ℚ) ≤ z := by
      have hh := (abs_le.mp hx).1
      dsimp [Grid.point] at hh
      exact (mul_le_mul_iff_right₀ hδ).mp (by nlinarith [hh])
    have hu : (z : ℚ) ≤ m := by
      have hh := (abs_le.mp hx).2
      dsimp [Grid.point] at hh
      exact (mul_le_mul_iff_right₀ hδ).mp (by nlinarith [hh])
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem card_closedPoints {δ : ℚ} (hδ : 0 < δ) (m : ℕ) :
    (closedPoints δ m).card = 2 * m + 1 := by
  rw [closedPoints, Finset.card_image_of_injective _ (Grid.point_injective hδ.ne' 0),
    Int.card_Icc]
  omega

theorem card_points_six {δ : ℚ} (hδ : 0 < δ) (k : ℕ) :
    (points δ (6 * k * δ)).card = 12 * k := by
  have he : (6 : ℚ) * k * δ = -(6 * k * δ) + (12 * k : ℕ) * δ := by
    push_cast
    ring
  unfold points
  conv_lhs => arg 1; arg 4; rw [he]
  rw [Grid.card_intervalPoints_aligned hδ]

theorem categoryPoints_zero {δ : ℚ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) :
    categoryPoints δ (6 * k * δ) 0 = closedPoints δ (2 * k) := by
  ext x
  simp only [categoryPoints, Finset.mem_filter, points, Grid.mem_intervalPoints hδ,
    Set.mem_Ico, category_eq_zero, mem_closedPoints hδ]
  have hp : (0 : ℚ) < k := by exact_mod_cast hk
  push_cast
  constructor
  · rintro ⟨⟨hg, _⟩, hx⟩
    exact ⟨hg, by nlinarith⟩
  · rintro ⟨hg, hx⟩
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    exact ⟨⟨hg, by nlinarith, by nlinarith⟩, by nlinarith⟩

theorem categoryPoints_zero_one {δ : ℚ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) :
    (points δ (6 * k * δ)).filter (fun x => category (6 * k * δ) x ≠ 2) =
      closedPoints δ (4 * k) := by
  ext x
  have hR : (0 : ℚ) ≤ 6 * k * δ := by positivity
  simp only [Finset.mem_filter, points, Grid.mem_intervalPoints hδ,
    Set.mem_Ico, ne_eq, category_eq_two hR, not_lt, mem_closedPoints hδ]
  have hp : (0 : ℚ) < k := by exact_mod_cast hk
  push_cast
  constructor
  · rintro ⟨⟨hg, _⟩, hx⟩
    exact ⟨hg, by nlinarith⟩
  · rintro ⟨hg, hx⟩
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    exact ⟨⟨hg, by nlinarith, by nlinarith⟩, by nlinarith⟩

theorem card_categoryPoints_zero {δ : ℚ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) :
    (categoryPoints δ (6 * k * δ) 0).card = 4 * k + 1 := by
  rw [categoryPoints_zero hδ hk, card_closedPoints hδ]
  omega

theorem card_categoryPoints_two {δ : ℚ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) :
    (categoryPoints δ (6 * k * δ) 2).card = 4 * k - 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := points δ (6 * k * δ))
    (fun x => category (6 * k * δ) x = 2)
  rw [categoryPoints_zero_one hδ hk, card_closedPoints hδ, card_points_six hδ] at h
  change (categoryPoints δ (6 * k * δ) 2).card + _ = _ at h
  omega

theorem card_categoryPoints_one {δ : ℚ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) :
    (categoryPoints δ (6 * k * δ) 1).card = 4 * k := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := points δ (6 * k * δ)) (t := (Finset.univ : Finset (Fin 3)))
    (f := category (6 * k * δ)) (by simp)
  change _ = ∑ c : Fin 3, (categoryPoints δ (6 * k * δ) c).card at h
  rw [card_points_six hδ] at h
  rw [Fin.sum_univ_three] at h
  rw [card_categoryPoints_zero hδ hk, card_categoryPoints_two hδ hk] at h
  omega

/-- Ordered pairs satisfying the category relaxation in one coordinate. -/
def candidatePairs1 (δ R : ℚ) : Finset (ℚ × ℚ) :=
  ((points δ R).product (points δ R)).filter
    (fun p => (category R p.1).val + (category R p.2).val ≤ 2)

theorem card_candidatePairs1_eq_sum (δ R : ℚ) :
    (candidatePairs1 δ R).card =
      ∑ a : Fin 3, ∑ b : Fin 3,
        if a.val + b.val ≤ 2 then
          (categoryPoints δ R a).card * (categoryPoints δ R b).card else 0 := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := candidatePairs1 δ R) (t := (Finset.univ : Finset (Fin 3 × Fin 3)))
    (f := fun p => (category R p.1, category R p.2)) (by simp)
  rw [h, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have he : (candidatePairs1 δ R).filter
      (fun p => (category R p.1, category R p.2) = (a, b)) =
      if a.val + b.val ≤ 2 then
        (categoryPoints δ R a).product (categoryPoints δ R b) else ∅ := by
    ext p
    by_cases hab : a.val + b.val ≤ 2
    · rw [ite_eq_left hab]
      constructor
      · intro hp
        obtain ⟨hc, he⟩ := Finset.mem_filter.mp hp
        have hg := Finset.mem_product.mp (Finset.mem_filter.mp hc).1
        have ha := congrArg Prod.fst he
        have hb := congrArg Prod.snd he
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hg.1, ha⟩, Finset.mem_filter.mpr ⟨hg.2, hb⟩⟩
      · intro hp
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
        obtain ⟨hx, ha⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy, hb⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, hy⟩, by simpa [ha, hb] using hab⟩,
          Prod.ext ha hb⟩
    · rw [ite_eq_right hab]
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      obtain ⟨hc, he⟩ := Finset.mem_filter.mp hp
      have hgood := (Finset.mem_filter.mp hc).2
      have ha : category R p.1 = a := congrArg Prod.fst he
      have hb : category R p.2 = b := congrArg Prod.snd he
      exact hab (by simpa only [ha, hb] using hgood)
  rw [he]
  split_ifs <;> simp

/-- Exact natural count, with no truncated subtraction hidden in the formula. -/
theorem card_candidatePairs1_add_one {δ : ℚ} (hδ : 0 < δ)
    {k : ℕ} (hk : 0 < k) :
    (candidatePairs1 δ (6 * k * δ)).card + 1 = 96 * k ^ 2 + 16 * k := by
  rw [card_candidatePairs1_eq_sum]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num
  rw [card_categoryPoints_zero hδ hk, card_categoryPoints_one hδ hk,
    card_categoryPoints_two hδ hk]
  have ht : 4 * k - 1 + 1 = 4 * k := by omega
  nlinarith

/-- The exact candidate fraction when `m = R/δ` is positive and divisible by 6. -/
def candidateFraction (m : ℝ) : ℝ := 2 / 3 + 2 / (3 * m) - 1 / (4 * m ^ 2)

theorem card_candidatePairs1_real {δ : ℚ} (hδ : 0 < δ)
    {k : ℕ} (hk : 0 < k) :
    ((candidatePairs1 δ (6 * k * δ)).card : ℝ) =
      (12 * (k : ℝ)) ^ 2 * candidateFraction (6 * k) := by
  have hr : ((candidatePairs1 δ (6 * k * δ)).card : ℝ) + 1 =
      96 * (k : ℝ) ^ 2 + 16 * k := by exact_mod_cast (card_candidatePairs1_add_one hδ hk)
  unfold candidateFraction
  field_simp
  nlinarith

theorem candidatePairs1_fraction {δ : ℚ} (hδ : 0 < δ)
    {k : ℕ} (hk : 0 < k) :
    ((candidatePairs1 δ (6 * k * δ)).card : ℝ) /
        ((points δ (6 * k * δ)).card : ℝ) ^ 2 =
      candidateFraction (6 * k) := by
  rw [card_candidatePairs1_real hδ hk, card_points_six hδ]
  push_cast
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (by positivity))

/-- Split a tuple of coordinate pairs into its two endpoint vectors. -/
def splitPairs {n : ℕ} (p : Fin n → ℚ × ℚ) : (Fin n → ℚ) × (Fin n → ℚ) :=
  (fun i => (p i).1, fun i => (p i).2)

theorem splitPairs_injective {n : ℕ} : Function.Injective (@splitPairs n) := by
  intro p q h
  funext i
  exact Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)

/-- Product enumeration of all ordered candidate endpoint pairs. -/
def candidatePairs {n : ℕ} (δ R : ℚ) :
    Finset ((Fin n → ℚ) × (Fin n → ℚ)) :=
  (Fintype.piFinset (fun _ : Fin n => candidatePairs1 δ R)).image splitPairs

theorem mem_candidatePairs {n : ℕ} (δ R : ℚ) (x y : Fin n → ℚ) :
    (x, y) ∈ candidatePairs δ R ↔
      x ∈ Grid.boxPoints δ 0 (fun _ => -R) (fun _ => R) ∧
      y ∈ Grid.boxPoints δ 0 (fun _ => -R) (fun _ => R) ∧ Candidate R x y := by
  simp only [candidatePairs, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, he⟩
    have hx : ∀ i, (p i).1 = x i := fun i => congrFun (congrArg Prod.fst he) i
    have hy : ∀ i, (p i).2 = y i := fun i => congrFun (congrArg Prod.snd he) i
    simp only [Fintype.mem_piFinset, candidatePairs1, Finset.mem_filter] at hp
    have hpp (i : Fin n) : (p i).1 ∈ points δ R ∧ (p i).2 ∈ points δ R :=
      Finset.mem_product.mp (hp i).1
    refine ⟨?_, ?_, ?_⟩
    · exact Fintype.mem_piFinset.mpr (fun i => by simpa [points, hx i] using (hpp i).1)
    · exact Fintype.mem_piFinset.mpr (fun i => by simpa [points, hy i] using (hpp i).2)
    · intro i
      simpa [hx i, hy i] using (hp i).2
  · rintro ⟨hx, hy, hc⟩
    refine ⟨fun i => (x i, y i), ?_, rfl⟩
    simp only [Fintype.mem_piFinset, candidatePairs1, Finset.mem_filter]
    have hx' := Fintype.mem_piFinset.mp hx
    have hy' := Fintype.mem_piFinset.mp hy
    exact fun i => ⟨Finset.mem_product.mpr ⟨hx' i, hy' i⟩, hc i⟩

theorem card_candidatePairs {n : ℕ} (δ R : ℚ) :
    (candidatePairs (n := n) δ R).card = (candidatePairs1 δ R).card ^ n := by
  rw [candidatePairs, Finset.card_image_of_injective _ splitPairs_injective,
    Fintype.card_piFinset]
  simp

theorem card_candidatePairs_real {n : ℕ} {δ : ℚ} (hδ : 0 < δ)
    {k : ℕ} (hk : 0 < k) :
    ((candidatePairs (n := n) δ (6 * k * δ)).card : ℝ) =
      ((12 * (k : ℝ)) ^ 2 * candidateFraction (6 * k)) ^ n := by
  rw [card_candidatePairs, Nat.cast_pow, card_candidatePairs1_real hδ hk]

theorem candidatePairs1_fraction_of_six_dvd {δ R : ℚ} (hδ : 0 < δ)
    {m : ℕ} (hm : 6 ∣ m) (hp : 0 < m) (hR : R = m * δ) :
    ((candidatePairs1 δ R).card : ℝ) / ((points δ R).card : ℝ) ^ 2 =
      candidateFraction m := by
  obtain ⟨k, rfl⟩ := hm
  subst R
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using candidatePairs1_fraction hδ (by omega)

theorem card_candidatePairs_real_of_six_dvd {n : ℕ} {δ R : ℚ} (hδ : 0 < δ)
    {m : ℕ} (hm : 6 ∣ m) (hp : 0 < m) (hR : R = m * δ) :
    ((candidatePairs (n := n) δ R).card : ℝ) =
      ((2 * (m : ℝ)) ^ 2 * candidateFraction m) ^ n := by
  obtain ⟨k, rfl⟩ := hm
  subst R
  simpa only [Nat.cast_mul, Nat.cast_ofNat, show (2 : ℝ) * (6 * k) = 12 * k by ring]
    using card_candidatePairs_real (n := n) hδ (by omega)

/-- Subtype version of the actual grid box already used by T12. -/
def gridPoints {n : ℕ} (δ R : ℚ) : Finset (Grid.grid n δ) :=
  Geometry.gridBoxPoints δ (fun _ => -R) (2 * R)

@[simp] theorem mem_gridPoints {n : ℕ} {δ R : ℚ} (hδ : 0 < δ)
    (x : Grid.grid n δ) : x ∈ gridPoints δ R ↔ x.val ∈ cube R := by
  rw [gridPoints, Geometry.mem_gridBoxPoints hδ]
  have he : -R + 2 * R = R := by ring
  simp only [he, Set.mem_Ico, mem_cube]

/-- The finite candidate set on T12's actual grid-vector type. -/
def gridCandidatePairs {n : ℕ} (δ R : ℚ) :
    Finset ((Grid.grid n δ) × (Grid.grid n δ)) :=
  ((gridPoints δ R).product (gridPoints δ R)).filter
    (fun p => Candidate R p.1.val p.2.val)

def forgetPair {n : ℕ} {δ : ℚ} (p : Grid.grid n δ × Grid.grid n δ) :
    (Fin n → ℚ) × (Fin n → ℚ) := (p.1.val, p.2.val)

theorem forgetPair_injective {n : ℕ} {δ : ℚ} :
    Function.Injective (@forgetPair n δ) := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem image_gridCandidatePairs {n : ℕ} {δ R : ℚ} (hδ : 0 < δ) :
    (gridCandidatePairs (n := n) δ R).image forgetPair = candidatePairs δ R := by
  ext ⟨x, y⟩
  rw [mem_candidatePairs]
  constructor
  · rintro hp
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hp
    have hx : p.1.val = x := congrArg Prod.fst he
    have hy : p.2.val = y := congrArg Prod.snd he
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpx, hpy⟩ := Finset.mem_product.mp hp
    have hpx := (mem_gridPoints hδ p.1).mp hpx
    have hpy := (mem_gridPoints hδ p.2).mp hpy
    have hg (z : Grid.grid n δ) : z.val ∈ Grid.translatedGrid δ 0 := by
      simpa only [Grid.mem_translatedGrid, sub_zero] using z.property
    refine ⟨(Grid.mem_boxPoints hδ).mpr ⟨?_, ?_⟩,
      (Grid.mem_boxPoints hδ).mpr ⟨?_, ?_⟩, ?_⟩
    · simpa [hx] using hg p.1
    · simpa [hx] using hpx
    · simpa [hy] using hg p.2
    · simpa [hy] using hpy
    · simpa [hx, hy] using hc
  · rintro ⟨hx, hy, hc⟩
    obtain ⟨hxg, hxc⟩ := (Grid.mem_boxPoints hδ).mp hx
    obtain ⟨hyg, hyc⟩ := (Grid.mem_boxPoints hδ).mp hy
    have hxg : x ∈ Grid.grid n δ := by
      simpa only [Grid.mem_translatedGrid, sub_zero] using hxg
    have hyg : y ∈ Grid.grid n δ := by
      simpa only [Grid.mem_translatedGrid, sub_zero] using hyg
    let x' : Grid.grid n δ := ⟨x, hxg⟩
    let y' : Grid.grid n δ := ⟨y, hyg⟩
    refine Finset.mem_image.mpr ⟨(x', y'), Finset.mem_filter.mpr ⟨?_, hc⟩, rfl⟩
    exact Finset.mem_product.mpr
      ⟨(mem_gridPoints hδ x').mpr hxc, (mem_gridPoints hδ y').mpr hyc⟩

theorem card_gridCandidatePairs {n : ℕ} {δ R : ℚ} (hδ : 0 < δ) :
    (gridCandidatePairs (n := n) δ R).card = (candidatePairs (n := n) δ R).card := by
  rw [← image_gridCandidatePairs hδ,
    Finset.card_image_of_injective _ forgetPair_injective]

theorem card_gridCandidatePairs_real_of_six_dvd {n : ℕ} {δ R : ℚ} (hδ : 0 < δ)
    {m : ℕ} (hm : 6 ∣ m) (hp : 0 < m) (hR : R = m * δ) :
    ((gridCandidatePairs (n := n) δ R).card : ℝ) =
      ((2 * (m : ℝ)) ^ 2 * candidateFraction m) ^ n := by
  rw [card_gridCandidatePairs hδ, card_candidatePairs_real_of_six_dvd hδ hm hp hR]

end LinftySVP.Search.Internal
