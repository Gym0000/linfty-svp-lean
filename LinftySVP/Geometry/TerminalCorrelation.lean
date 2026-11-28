import LinftySVP.Grid.IntervalCount
import LinftySVP.Lattice.Shortest

/-! # Exact discrete terminal correlation and packing

The endpoints are half open. `Aligned` records that both half widths, rather
than merely both widths, are integer multiples of the grid step.
-/

noncomputable section

open scoped BigOperators Classical

namespace LinftySVP.Geometry.TerminalCorrelation

def outerPoints (δ R : ℚ) : Finset ℚ := Grid.intervalPoints δ 0 (-R) R

def innerPoints (δ ell : ℚ) : Finset ℚ :=
  Grid.intervalPoints δ 0 (-(ell / 2)) (ell / 2)

def reflect (δ x : ℚ) : ℚ := -δ - x

def Aligned (δ R ell : ℚ) : Prop :=
  (∃ m : ℕ, R = m * δ) ∧ ∃ k : ℕ, ell / 2 = k * δ

def g (δ R ell x : ℚ) : ℝ :=
  (if x ∈ outerPoints δ R then 2 else 0) -
    (if x ∈ innerPoints δ ell then 1 else 0)

def Compatible (δ R ell x y : ℚ) : Prop :=
  x ∈ outerPoints δ R ∧ y ∈ outerPoints δ R ∧
    (x ∈ innerPoints δ ell ∨ y ∈ innerPoints δ ell)

def compatiblePoints (δ R ell w : ℚ) : Finset ℚ :=
  (outerPoints δ R).filter (fun x => Compatible δ R ell x (x - w))

def correlation (δ R ell w : ℚ) : ℝ :=
  (δ : ℝ) * (compatiblePoints δ R ell w).card

def outerBox {n : ℕ} (δ R : ℚ) : Finset (Fin n → ℚ) :=
  Grid.boxPoints δ 0 (fun _ => -R) (fun _ => R)

def innerBox {n : ℕ} (δ ell : ℚ) : Finset (Fin n → ℚ) :=
  Grid.boxPoints δ 0 (fun _ => -(ell / 2)) (fun _ => ell / 2)

def CompatibleND {n : ℕ} (δ R ell : ℚ) (x y : Fin n → ℚ) : Prop :=
  ∀ i, Compatible δ R ell (x i) (y i)

def freePairs {n : ℕ} (B : RationalBasis n) (δ R ell : ℚ) :
    Finset ((Fin n → ℚ) × (Fin n → ℚ)) :=
  ((outerBox δ R).product (outerBox δ R)).filter
    (fun p => CompatibleND δ R ell p.1 p.2 ∧ p.1 - p.2 ∈ lattice B)

theorem inner_subset_outer {δ R ell : ℚ} (hδ : 0 < δ) (h : ell / 2 ≤ R) :
    innerPoints δ ell ⊆ outerPoints δ R := by
  intro x hx
  obtain ⟨hg, hlo, hhi⟩ := (Grid.mem_intervalPoints hδ).mp hx
  exact (Grid.mem_intervalPoints hδ).mpr ⟨hg, by linarith, by linarith⟩

theorem g_nonneg {δ R ell : ℚ} (hδ : 0 < δ) (h : ell / 2 ≤ R) (x : ℚ) :
    0 ≤ g δ R ell x := by
  by_cases hi : x ∈ innerPoints δ ell
  · simp [g, hi, (inner_subset_outer hδ h) hi]
  · simp only [g, if_neg hi, sub_zero]
    split_ifs <;> norm_num

theorem g_eq_zero_of_not_mem {δ R ell x : ℚ} (hδ : 0 < δ)
    (h : ell / 2 ≤ R) (hx : x ∉ outerPoints δ R) : g δ R ell x = 0 := by
  have hb : x ∉ innerPoints δ ell := fun hb => hx (inner_subset_outer hδ h hb)
  simp [g, hx, hb]

private theorem indexed_mem_symmetric {δ : ℚ} (hδ : 0 < δ) (m : ℕ) (k : ℤ) :
    δ * k ∈ Grid.intervalPoints δ 0 (-(m : ℚ) * δ) ((m : ℚ) * δ) ↔
      -(m : ℤ) ≤ k ∧ k < m := by
  rw [Grid.mem_intervalPoints hδ]
  have hg : δ * (k : ℚ) ∈ Grid.translatedGrid1 δ 0 :=
    ⟨k, by simp [Grid.point]⟩
  simp only [hg, true_and, Set.mem_Ico]
  constructor
  · rintro ⟨hl, hu⟩
    have hl' : -(m : ℚ) ≤ k := (mul_le_mul_iff_right₀ hδ).mp (by nlinarith [hl])
    have hu' : (k : ℚ) < m := (mul_lt_mul_iff_right₀ hδ).mp (by nlinarith [hu])
    exact ⟨by exact_mod_cast hl', by exact_mod_cast hu'⟩
  · rintro ⟨hl, hu⟩
    have hl' : -(m : ℚ) ≤ k := by exact_mod_cast hl
    have hu' : (k : ℚ) < m := by exact_mod_cast hu
    exact ⟨by nlinarith, by nlinarith⟩

theorem reflect_mem_symmetric {δ : ℚ} (hδ : 0 < δ) (m : ℕ) (x : ℚ) :
    reflect δ x ∈ Grid.intervalPoints δ 0 (-(m : ℚ) * δ) ((m : ℚ) * δ) ↔
      x ∈ Grid.intervalPoints δ 0 (-(m : ℚ) * δ) ((m : ℚ) * δ) := by
  have hforward (x : ℚ)
      (hx : x ∈ Grid.intervalPoints δ 0 (-(m : ℚ) * δ) ((m : ℚ) * δ)) :
      reflect δ x ∈ Grid.intervalPoints δ 0 (-(m : ℚ) * δ) ((m : ℚ) * δ) := by
    obtain ⟨⟨k, hk⟩, _⟩ := (Grid.mem_intervalPoints hδ).mp hx
    have hx' : x = δ * k := by simpa [Grid.point] using hk.symm
    rw [hx'] at hx ⊢
    have hm := (indexed_mem_symmetric hδ m k).mp hx
    have he : reflect δ (δ * k) = δ * ((-1 - k : ℤ) : ℚ) := by
      simp [reflect]; ring
    rw [he, indexed_mem_symmetric hδ]
    omega
  constructor
  · intro hx
    have := hforward (reflect δ x) hx
    simpa [reflect] using this
  · exact hforward x

theorem reflect_mem_outer {δ R ell : ℚ} (hδ : 0 < δ)
    (ha : Aligned δ R ell) (x : ℚ) :
    reflect δ x ∈ outerPoints δ R ↔ x ∈ outerPoints δ R := by
  obtain ⟨m, hm⟩ := ha.1
  subst R
  simpa [outerPoints, neg_mul] using reflect_mem_symmetric hδ m x

theorem reflect_mem_inner {δ R ell : ℚ} (hδ : 0 < δ)
    (ha : Aligned δ R ell) (x : ℚ) :
    reflect δ x ∈ innerPoints δ ell ↔ x ∈ innerPoints δ ell := by
  obtain ⟨k, hk⟩ := ha.2
  simpa [innerPoints, hk, neg_mul] using reflect_mem_symmetric hδ k x

theorem cross_counts_eq {δ R ell : ℚ} (hδ : 0 < δ)
    (ha : Aligned δ R ell) (w : ℚ) :
    ((innerPoints δ ell).filter (fun x => x - w ∈ outerPoints δ R)).card =
      ((outerPoints δ R).filter (fun x => x - w ∈ innerPoints δ ell)).card := by
  classical
  let f : ℚ → ℚ := fun x => w - δ - x
  have hsub (x : ℚ) : f x - w = reflect δ x := by dsimp [f, reflect]; ring
  have heq (x : ℚ) : f x = reflect δ (x - w) := by dsimp [f, reflect]; ring
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    obtain ⟨hx, hy⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    exact ⟨by rw [heq]; exact (reflect_mem_outer hδ ha _).mpr hy,
      by rw [hsub]; exact (reflect_mem_inner hδ ha _).mpr hx⟩
  · intro x hx y hy he
    dsimp [f] at he
    linarith
  · intro y hy
    obtain ⟨hy, hx⟩ := Finset.mem_filter.mp hy
    refine ⟨f y, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [heq]
      exact (reflect_mem_inner hδ ha _).mpr hx
    · rw [hsub]
      exact (reflect_mem_outer hδ ha _).mpr hy
    · dsimp [f]; ring

/-- Inclusion and exclusion, with the second cross term reflected about
`-δ/2`. The sum is over precisely the finite inner interval. -/
theorem correlation_identity {δ R ell : ℚ} (hδ : 0 < δ)
    (ha : Aligned δ R ell) (h : ell / 2 ≤ R) (w : ℚ) :
    correlation δ R ell w =
      (δ : ℝ) * ∑ x ∈ innerPoints δ ell, g δ R ell (x - w) := by
  classical
  let A := (innerPoints δ ell).filter (fun x => x - w ∈ outerPoints δ R)
  let C := (outerPoints δ R).filter (fun x => x - w ∈ innerPoints δ ell)
  let E := (innerPoints δ ell).filter (fun x => x - w ∈ innerPoints δ ell)
  have hs := inner_subset_outer hδ h
  have hU : compatiblePoints δ R ell w = A ∪ C := by
    apply Finset.ext
    intro x
    change x ∈ (outerPoints δ R).filter (fun x => Compatible δ R ell x (x - w)) ↔
      x ∈ A ∪ C
    rw [Finset.mem_filter, Finset.mem_union]
    change (x ∈ outerPoints δ R ∧
      (x ∈ outerPoints δ R ∧ x - w ∈ outerPoints δ R ∧
      (x ∈ innerPoints δ ell ∨ x - w ∈ innerPoints δ ell))) ↔ _
    simp only [A, C, Finset.mem_filter]
    constructor
    · rintro ⟨hx, _, hy, hb | hb⟩
      · exact Or.inl ⟨hb, hy⟩
      · exact Or.inr ⟨hx, hb⟩
    · rintro (⟨hb, hy⟩ | ⟨hx, hb⟩)
      · exact ⟨hs hb, hs hb, hy, Or.inl hb⟩
      · exact ⟨hx, hx, hs hb, Or.inr hb⟩
  have hE : A ∩ C = E := by
    ext x
    simp only [A, C, E, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hb, _⟩, ⟨_, hy⟩⟩
      exact ⟨hb, hy⟩
    · rintro ⟨hb, hy⟩
      exact ⟨⟨hb, hs hy⟩, ⟨hs hb, hy⟩⟩
  have hc : A.card = C.card := cross_counts_eq hδ ha w
  have hcard : ((compatiblePoints δ R ell w).card : ℝ) + E.card =
      (A.card : ℝ) + C.card := by
    rw [hU, ← hE]
    exact_mod_cast Finset.card_union_add_card_inter A C
  have hg : (∑ x ∈ innerPoints δ ell, g δ R ell (x - w)) =
      2 * (A.card : ℝ) - E.card := by
    simp only [g, Finset.sum_sub_distrib]
    have hA : (∑ x ∈ innerPoints δ ell,
        if x - w ∈ outerPoints δ R then (2 : ℝ) else 0) = 2 * (A.card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [A, mul_comm]
    have hE' : (∑ x ∈ innerPoints δ ell,
        if x - w ∈ innerPoints δ ell then (1 : ℝ) else 0) = E.card := by
      rw [← Finset.sum_filter]
      simp [E]
    rw [hA, hE']
  unfold correlation
  rw [hg]
  congr 1
  exact eq_sub_iff_add_eq.mpr (by simpa [hc, two_mul] using hcard)

private theorem sum_translate (S T : Finset ℚ) (f : ℚ → ℝ) (w : ℚ)
    (hf : ∀ x, x ∉ T → f x = 0) :
    (∑ x ∈ S, f (x - w)) = ∑ t ∈ T, if t + w ∈ S then f t else 0 := by
  have hexpand (x : ℚ) : f (x - w) =
      ∑ t ∈ T, if t = x - w then f t else 0 := by
    by_cases hx : x - w ∈ T
    · simp [hx]
    · simp [hx, hf _ hx]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have he (x : ℚ) : t = x - w ↔ x = t + w := by constructor <;> intro h <;> linarith
  simp_rw [he]
  simp

theorem correlation_shifted {δ R ell : ℚ} (hδ : 0 < δ)
    (ha : Aligned δ R ell) (h : ell / 2 ≤ R) (w : ℚ) :
    correlation δ R ell w = (δ : ℝ) *
      ∑ t ∈ outerPoints δ R, if t + w ∈ innerPoints δ ell then g δ R ell t else 0 := by
  rw [correlation_identity hδ ha h]
  congr 1
  exact sum_translate _ _ _ _ (fun x hx => g_eq_zero_of_not_mem hδ h hx)

@[simp] theorem mem_outerBox {n : ℕ} {δ R : ℚ} {x : Fin n → ℚ} :
    x ∈ outerBox δ R ↔ ∀ i, x i ∈ outerPoints δ R := by
  exact Fintype.mem_piFinset

@[simp] theorem mem_innerBox {n : ℕ} {δ ell : ℚ} {x : Fin n → ℚ} :
    x ∈ innerBox δ ell ↔ ∀ i, x i ∈ innerPoints δ ell := by
  exact Fintype.mem_piFinset

theorem correlation_product_shifted {n : ℕ} {δ R ell : ℚ} (hδ : 0 < δ)
    (ha : Aligned δ R ell) (h : ell / 2 ≤ R) (w : Fin n → ℚ) :
    (∏ i, correlation δ R ell (w i)) = (δ : ℝ) ^ n *
      ∑ t ∈ outerBox δ R,
        if t + w ∈ innerBox δ ell then ∏ i, g δ R ell (t i) else 0 := by
  simp_rw [correlation_shifted hδ ha h]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Fintype.prod_ite_zero]
  have he : (∀ i, t i + w i ∈ innerPoints δ ell) ↔ t + w ∈ innerBox δ ell := by
    simp only [mem_innerBox, Pi.add_apply]
  by_cases ht' : t + w ∈ innerBox δ ell
  · simp only [if_pos ht', if_pos (he.mpr ht')]
  · have hp : ¬ ∀ i, t i + w i ∈ innerPoints δ ell := fun hp => ht' (he.mp hp)
    simp only [if_neg ht', if_neg hp]

theorem weighted_interval_mass {δ R ell : ℚ} (hδ : 0 < δ)
    (ha : Aligned δ R ell) (h : ell / 2 ≤ R) :
    (δ : ℝ) * (∑ t ∈ outerPoints δ R, g δ R ell t) = 4 * (R : ℝ) - ell := by
  obtain ⟨m, hm⟩ := ha.1
  obtain ⟨k, hk⟩ := ha.2
  have hI : (δ : ℝ) * (outerPoints δ R).card = 2 * (R : ℝ) := by
    have he : R = -R + (2 * m : ℕ) * δ := by push_cast; nlinarith [hm]
    have hc : (outerPoints δ R).card = 2 * m := by
      change (Grid.intervalPoints δ 0 (-R) R).card = _
      nth_rw 2 [he]
      exact Grid.card_intervalPoints_aligned hδ 0 (-R) (2 * m)
    rw [hc]
    push_cast
    have hm' : (R : ℝ) = (m : ℝ) * δ := by exact_mod_cast hm
    nlinarith
  have hB : (δ : ℝ) * (innerPoints δ ell).card = ell := by
    have he : ell / 2 = -(ell / 2) + (2 * k : ℕ) * δ := by push_cast; nlinarith [hk]
    have hc : (innerPoints δ ell).card = 2 * k := by
      change (Grid.intervalPoints δ 0 (-(ell / 2)) (ell / 2)).card = _
      nth_rw 2 [he]
      exact Grid.card_intervalPoints_aligned hδ 0 (-(ell / 2)) (2 * k)
    rw [hc]
    push_cast
    have hk' : (ell : ℝ) / 2 = (k : ℝ) * δ := by exact_mod_cast hk
    nlinarith
  have hs := inner_subset_outer hδ h
  have hfilter : (outerPoints δ R).filter (fun x => x ∈ innerPoints δ ell) =
      innerPoints δ ell := by ext x; simp only [Finset.mem_filter]; exact
        ⟨fun hx => hx.2, fun hx => ⟨hs hx, hx⟩⟩
  have hsum : (∑ t ∈ outerPoints δ R, g δ R ell t) =
      2 * ((outerPoints δ R).card : ℝ) - (innerPoints δ ell).card := by
    simp only [g, Finset.sum_sub_distrib]
    have h₁ : (∑ t ∈ outerPoints δ R, if t ∈ outerPoints δ R then (2 : ℝ) else 0) =
        2 * ((outerPoints δ R).card : ℝ) := by simp [mul_comm]
    have h₂ : (∑ t ∈ outerPoints δ R, if t ∈ innerPoints δ ell then (1 : ℝ) else 0) =
        (innerPoints δ ell).card := by rw [← Finset.sum_filter, hfilter]; simp
    rw [h₁, h₂]
  rw [hsum]
  nlinarith

theorem weighted_box_mass {n : ℕ} {δ R ell : ℚ} (hδ : 0 < δ)
    (ha : Aligned δ R ell) (h : ell / 2 ≤ R) :
    (δ : ℝ) ^ n * (∑ t ∈ outerBox (n := n) δ R, ∏ i, g δ R ell (t i)) =
      (4 * (R : ℝ) - ell) ^ n := by
  rw [show (∑ t ∈ outerBox (n := n) δ R, ∏ i, g δ R ell (t i)) =
      (∑ t ∈ outerPoints δ R, g δ R ell t) ^ n by
    simpa only [outerBox, Grid.boxPoints, Pi.zero_apply, outerPoints, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_univ_sum (fun _ : Fin n => outerPoints δ R)
        (fun _ t => g δ R ell t)).symm]
  rw [← mul_pow, weighted_interval_mass hδ ha h]

theorem innerBox_lattice_unique {n : ℕ} {δ ell : ℚ} (hδ : 0 < δ)
    (hell : 0 < ell) (B : RationalBasis n)
    (hshort : ∀ w ∈ lattice B, w ≠ 0 → (ell : ℝ) ≤ infNorm w)
    {t u v : Fin n → ℚ} (hu : u ∈ lattice B) (hv : v ∈ lattice B)
    (htu : t + u ∈ innerBox δ ell) (htv : t + v ∈ innerBox δ ell) : u = v := by
  have hbox {x : Fin n → ℚ} (hx : x ∈ innerBox δ ell) : x ∈ midpointCube ell := by
    intro i
    exact ((Grid.mem_intervalPoints hδ).mp ((mem_innerBox.mp hx) i)).2
  by_contra hne
  have hlt := infNorm_sub_lt_of_mem_midpointCube hell (hbox htu) (hbox htv)
  have he : (t + u) - (t + v) = u - v := by abel
  rw [he] at hlt
  exact (not_lt_of_ge (hshort (u - v) (sub_mem_lattice hu hv)
    (sub_ne_zero.mpr hne))) hlt

theorem finite_lattice_packing {n : ℕ} {δ R ell : ℚ} (hδ : 0 < δ)
    (ha : Aligned δ R ell) (hell : 0 < ell) (h : ell / 2 ≤ R)
    (B : RationalBasis n)
    (hshort : ∀ w ∈ lattice B, w ≠ 0 → (ell : ℝ) ≤ infNorm w)
    (P : Finset (Fin n → ℚ)) (hP : ∀ w ∈ P, w ∈ lattice B) :
    (∑ w ∈ P, ∏ i, correlation δ R ell (w i)) ≤ (4 * (R : ℝ) - ell) ^ n := by
  have hbox (t : Fin n → ℚ) :
      (∑ w ∈ P, if t + w ∈ innerBox δ ell then ∏ i, g δ R ell (t i) else 0) ≤
        ∏ i, g δ R ell (t i) := by
    have hg : 0 ≤ ∏ i, g δ R ell (t i) :=
      Finset.prod_nonneg (fun i _ => g_nonneg hδ h (t i))
    by_cases hex : ∃ w ∈ P, t + w ∈ innerBox δ ell
    · obtain ⟨w, hw, htw⟩ := hex
      have hone : ∀ v ∈ P, v ≠ w → t + v ∉ innerBox δ ell := by
        intro v hv hne htv
        exact hne (innerBox_lattice_unique hδ hell B hshort (hP v hv) (hP w hw)
          htv htw)
      rw [Finset.sum_eq_single w]
      · simp [htw]
      · intro v hv hne
        simp [hone v hv hne]
      · simp [hw]
    · have hn : ∀ w ∈ P, t + w ∉ innerBox δ ell := by simpa using hex
      have hz : (∑ w ∈ P, if t + w ∈ innerBox δ ell then ∏ i, g δ R ell (t i)
          else 0) = 0 := Finset.sum_eq_zero (fun w hw => by simp [hn w hw])
      rw [hz]
      exact hg
  calc
    (∑ w ∈ P, ∏ i, correlation δ R ell (w i)) =
        (δ : ℝ) ^ n * ∑ w ∈ P, ∑ t ∈ outerBox δ R,
          if t + w ∈ innerBox δ ell then ∏ i, g δ R ell (t i) else 0 := by
      simp_rw [correlation_product_shifted hδ ha h]
      exact (Finset.mul_sum _ _ _).symm
    _ = (δ : ℝ) ^ n * ∑ t ∈ outerBox δ R, ∑ w ∈ P,
          if t + w ∈ innerBox δ ell then ∏ i, g δ R ell (t i) else 0 := by
      rw [Finset.sum_comm]
    _ ≤ (δ : ℝ) ^ n * ∑ t ∈ outerBox δ R, ∏ i, g δ R ell (t i) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => hbox t))
        (pow_nonneg (by exact_mod_cast hδ.le) _)
    _ = _ := weighted_box_mass hδ ha h

def differenceSupport {n : ℕ} (δ R : ℚ) : Finset (Fin n → ℚ) :=
  ((outerBox δ R).product (outerBox δ R)).image (fun p => p.1 - p.2)

/-- The exact finite set of first endpoints for a fixed vector difference. -/
def compatibleBoxPoints {n : ℕ} (δ R ell : ℚ) (w : Fin n → ℚ) :
    Finset (Fin n → ℚ) :=
  Fintype.piFinset (fun i => compatiblePoints δ R ell (w i))

theorem card_compatibleBoxPoints {n : ℕ} (δ R ell : ℚ) (w : Fin n → ℚ) :
    (δ : ℝ) ^ n * (compatibleBoxPoints δ R ell w).card =
      ∏ i, correlation δ R ell (w i) := by
  rw [compatibleBoxPoints, Fintype.card_piFinset, Nat.cast_prod]
  simp only [correlation, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem card_pair_fiber {n : ℕ} (δ R ell : ℚ) (w : Fin n → ℚ) :
    ((((outerBox δ R).product (outerBox δ R)).filter
      (fun p => CompatibleND δ R ell p.1 p.2 ∧ p.1 - p.2 = w)).card) =
      (compatibleBoxPoints δ R ell w).card := by
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨_, hc, he⟩ := Finset.mem_filter.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    have hsub : p.1 i - w i = p.2 i := by
      have := congrFun he i
      simp only [Pi.sub_apply] at this
      linarith
    apply Finset.mem_filter.mpr
    exact ⟨(hc i).1, by simpa [hsub] using hc i⟩
  · intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2.2
    have hq' := (Finset.mem_filter.mp hq).2.2
    apply Prod.ext he
    have := hp'.trans hq'.symm
    rw [he] at this
    exact sub_right_injective this
  · intro x hx
    have hc (i : Fin n) := (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hx) i)).2
    refine ⟨(x, x - w), Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · exact Finset.mem_product.mpr
        ⟨mem_outerBox.mpr (fun i => (hc i).1),
          mem_outerBox.mpr (fun i => (hc i).2.1)⟩
    · exact hc
    · ext i; simp

theorem freePairs_mass_eq_sum {n : ℕ} (B : RationalBasis n) (δ R ell : ℚ) :
    (δ : ℝ) ^ n * (freePairs B δ R ell).card =
      ∑ w ∈ (differenceSupport δ R).filter (fun w => w ∈ lattice B),
        ∏ i, correlation δ R ell (w i) := by
  let W := (differenceSupport (n := n) δ R).filter (fun w => w ∈ lattice B)
  have hsum := Finset.sum_fiberwise_of_maps_to
    (s := freePairs B δ R ell) (t := W) (g := fun p => p.1 - p.2)
    (fun p hp => by
      obtain ⟨hp, _, hl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, hl⟩)
    (fun _ => (1 : ℝ))
  have hfiber (w : Fin n → ℚ) (hw : w ∈ W) :
      ((freePairs B δ R ell).filter (fun p => p.1 - p.2 = w)).card =
        (compatibleBoxPoints δ R ell w).card := by
    rw [← card_pair_fiber]
    congr 1
    ext p
    simp only [freePairs, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hc, _⟩, he⟩
      exact ⟨hp, hc, he⟩
    · rintro ⟨hp, hc, he⟩
      exact ⟨⟨hp, hc, he ▸ (Finset.mem_filter.mp hw).2⟩, he⟩
  have hcards : ((freePairs B δ R ell).card : ℝ) =
      ∑ w ∈ W, ((compatibleBoxPoints δ R ell w).card : ℝ) := by
    have hs : ((freePairs B δ R ell).card : ℝ) =
        ∑ w ∈ W, (((freePairs B δ R ell).filter (fun p => p.1 - p.2 = w)).card : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hsum.symm
    rw [hs]
    exact Finset.sum_congr rfl (fun w hw => by rw [hfiber w hw])
  rw [hcards, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  exact card_compatibleBoxPoints δ R ell w

theorem freePairs_mass_le {n : ℕ} {δ R ell : ℚ} (hδ : 0 < δ)
    (ha : Aligned δ R ell) (hell : 0 < ell) (h : ell / 2 ≤ R)
    (B : RationalBasis n)
    (hshort : ∀ w ∈ lattice B, w ≠ 0 → (ell : ℝ) ≤ infNorm w) :
    (δ : ℝ) ^ n * (freePairs B δ R ell).card ≤ (4 * (R : ℝ) - ell) ^ n := by
  rw [freePairs_mass_eq_sum]
  exact finite_lattice_packing hδ ha hell h B hshort _
    (fun w hw => (Finset.mem_filter.mp hw).2)

theorem dimensional_balance {ell R : ℝ} (hell : 0 < ell) (hR : ell ≤ R) :
    (4 * R - ell) * ell / R ^ 2 ≤ 3 := by
  apply (div_le_iff₀ (sq_pos_of_pos (hell.trans_le hR))).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hR)
    (show 0 ≤ 3 * R - ell by linarith)]

/-- The scalar balance expressed in the actual radius and separation scale. -/
theorem dimensional_balance_pow {ell R : ℝ} (hell : 0 < ell) (hR : ell ≤ R)
    (n : ℕ) :
    (4 * R - ell) ^ n / R ^ (2 * n) ≤ (3 : ℝ) ^ n / ell ^ n := by
  have hp : 0 ≤ (4 * R - ell) * ell / R ^ 2 :=
    div_nonneg (mul_nonneg (by linarith) hell.le) (sq_nonneg _)
  have hpow := pow_le_pow_left₀ hp (dimensional_balance hell hR) n
  rw [div_pow, mul_pow, ← pow_mul] at hpow
  apply (le_div_iff₀ (pow_pos hell n)).mpr
  rw [div_mul_eq_mul_div]
  exact hpow

/-- The report estimate after substituting the root intensity
`A₀ = N D / (2R)^n`, with its prefactor explicit. -/
theorem root_intensity_cost_balance {ell R D N : ℝ}
    (hell : 0 < ell) (hR : ell ≤ R) (hD : 0 < D) (n : ℕ) :
    (N * D / (2 * R) ^ n) ^ 2 / D * (4 * R - ell) ^ n ≤
      (N ^ 2 * D / ((4 : ℝ) ^ n * ell ^ n)) * (3 : ℝ) ^ n := by
  have hbound := mul_le_mul_of_nonneg_left (dimensional_balance_pow hell hR n)
    (show 0 ≤ N ^ 2 * D / (4 : ℝ) ^ n by positivity)
  convert hbound using 1
  · simp only [div_pow, mul_pow, pow_mul]
    have he : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num
    rw [he, ← pow_mul R n 2, Nat.mul_comm n 2, pow_mul]
    field_simp
  · ring

end LinftySVP.Geometry.TerminalCorrelation
