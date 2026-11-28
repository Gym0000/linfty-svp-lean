import LinftySVP.Grid.IntervalCount
import LinftySVP.Grid.Quotient
import LinftySVP.Geometry.Basic

/-! # Exact finite moments of translated grid boxes

The combinatorial arguments below concern actual fibers of finite sets.  In
particular, a box center is an arbitrary rational vector; it need not belong to
the grid, even when it is obtained by dividing a grid vector by two.
-/

noncomputable section

open scoped BigOperators
open scoped Classical

namespace LinftySVP.Geometry

/-- Expectation with respect to the uniform law on a finite nonempty type. -/
def finiteAverage {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

theorem finiteAverage_nonneg {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ finiteAverage f :=
  div_nonneg (Finset.sum_nonneg (fun a _ => hf a)) (Nat.cast_nonneg _)

theorem finiteAverage_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    finiteAverage (fun a => f a + g a) = finiteAverage f + finiteAverage g := by
  simp only [finiteAverage, Finset.sum_add_distrib, add_div]

/-- The number of points of `S` having label `a`. -/
def fiberCount {V Q : Type*} [DecidableEq Q] (S : Finset V) (label : V → Q)
    (a : Q) : ℕ :=
  (S.filter (fun x => label x = a)).card

theorem fiberCount_real {V Q : Type*} [DecidableEq Q] (S : Finset V)
    (label : V → Q) (a : Q) :
    (fiberCount S label a : ℝ) = ∑ x ∈ S, if label x = a then (1 : ℝ) else 0 := by
  simp [fiberCount, Finset.sum_boole]

theorem sum_fiberCount {V Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : Finset V) (label : V → Q) :
    ∑ a, (fiberCount S label a : ℝ) = S.card := by
  simp_rw [fiberCount_real]
  rw [Finset.sum_comm]
  simp

theorem finiteAverage_fiberCount {V Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : Finset V) (label : V → Q) :
    finiteAverage (fun a => (fiberCount S label a : ℝ)) =
      S.card / (Fintype.card Q : ℝ) := by
  rw [finiteAverage, sum_fiberCount]

/-- Pair counting for two finite sets, with ordered pairs and all diagonal
terms retained. -/
theorem sum_fiberCount_mul {V Q : Type*} [Fintype Q] [DecidableEq Q]
    (S T : Finset V) (label : V → Q) :
    (∑ a, (fiberCount S label a : ℝ) * fiberCount T label a) =
      ∑ x ∈ S, ∑ y ∈ T, if label x = label y then (1 : ℝ) else 0 := by
  simp_rw [fiberCount_real, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : label x = label y
  · simp [h]
  · simp only [ite_mul, one_mul, zero_mul]
    simp [eq_comm, h]

theorem sum_fiberCount_sq {V Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : Finset V) (label : V → Q) :
    (∑ a, (fiberCount S label a : ℝ) ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S, if label x = label y then (1 : ℝ) else 0 := by
  simpa only [pow_two] using sum_fiberCount_mul S S label

/-- Cauchy--Schwarz for the normalized finite average. -/
theorem finiteAverage_mul_sq_le {Q : Type*} [Fintype Q]
    (f g : Q → ℝ) :
    (finiteAverage (fun a => f a * g a)) ^ 2 ≤
      finiteAverage (fun a => f a ^ 2) * finiteAverage (fun a => g a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simpa only [finiteAverage, div_pow, ← mul_div_mul_comm, pow_two] using
    div_le_div_of_nonneg_right h (sq_nonneg (Fintype.card Q : ℝ))

/-- If both second moments equal `M`, every mixed moment is bounded by `M`. -/
theorem finiteAverage_mul_le_of_second_moments {Q : Type*} [Fintype Q]
    (f g : Q → ℝ) (M : ℝ)
    (hf : finiteAverage (fun a => f a ^ 2) = M)
    (hg : finiteAverage (fun a => g a ^ 2) = M) :
    finiteAverage (fun a => f a * g a) ≤ M := by
  have hM : 0 ≤ M := hf ▸ finiteAverage_nonneg (fun a => sq_nonneg (f a))
  have h := finiteAverage_mul_sq_le f g
  rw [hf, hg] at h
  nlinarith [sq_nonneg (finiteAverage (fun a => f a * g a) - M)]

/-- The variance identity uses the same finite law as the two raw moments. -/
theorem finiteAverage_centered_sq {Q : Type*} [Fintype Q] [Nonempty Q]
    (f : Q → ℝ) (μ : ℝ) (hμ : finiteAverage f = μ) :
    finiteAverage (fun a => (f a - μ) ^ 2) =
      finiteAverage (fun a => f a ^ 2) - μ ^ 2 := by
  have hcard : (Fintype.card Q : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold finiteAverage at hμ ⊢
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, (div_eq_iff hcard).mp hμ]
  field_simp
  ring

/-- Number of points of `S` also lying in its translate by `w`. -/
def overlapCount {V : Type*} [AddCommGroup V] [DecidableEq V]
    (S : Finset V) (w : V) : ℕ :=
  (S.filter (fun x => x - w ∈ S)).card

theorem card_pairs_sub_eq {V : Type*} [AddCommGroup V] [DecidableEq V]
    (S : Finset V) (w : V) :
    ((S.product S).filter (fun p => p.1 - p.2 = w)).card = overlapCount S w := by
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨hx, ?_⟩
    have he' : p.1 - w = p.2 := by rw [← he]; abel
    simpa only [he'] using hy
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    apply Prod.ext hpq
    have := hp'.trans hq'.symm
    rw [hpq] at this
    exact sub_right_injective this
  · intro x hx
    obtain ⟨hx, hw⟩ := Finset.mem_filter.mp hx
    refine ⟨(x, x - w), ?_, rfl⟩
    simp [hx, hw]

theorem overlapCount_eq_zero_of_not_mem_differences {V : Type*}
    [AddCommGroup V] [DecidableEq V] (S : Finset V) {w : V}
    (hw : w ∉ (S.product S).image (fun p => p.1 - p.2)) :
    overlapCount S w = 0 := by
  rw [← card_pairs_sub_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp he
  exact hw (Finset.mem_image.mpr ⟨p, hp, he⟩)

/-- Discrete pair correlation, proved by regrouping the finite ordered pair set
by its difference. -/
theorem sum_fiberCount_sq_eq_tsum_overlap {V : Type*}
    [AddCommGroup V] [DecidableEq V] (S : Finset V) (L : AddSubgroup V)
    [Fintype (V ⧸ L)] :
    (∑ a, (fiberCount S (QuotientAddGroup.mk' L) a : ℝ) ^ 2) =
      ∑' w : L, (overlapCount S w : ℝ) := by
  classical
  let P := S.product S
  let W := P.image (fun p => p.1 - p.2)
  have hout (w : V) (hw : w ∉ W) :
      (Set.indicator (L : Set V) (fun w => (overlapCount S w : ℝ))) w = 0 := by
    by_cases hl : w ∈ L
    · simp only [Set.indicator_of_mem hl]
      rw [overlapCount_eq_zero_of_not_mem_differences S hw, Nat.cast_zero]
    · simp [hl]
  rw [show (∑' w : L, (overlapCount S w : ℝ)) =
    ∑' w : V, (Set.indicator (L : Set V) (fun w => (overlapCount S w : ℝ))) w
    from tsum_subtype (L : Set V) (fun w => (overlapCount S w : ℝ))]
  rw [tsum_eq_sum hout, sum_fiberCount_sq]
  have hsum := Finset.sum_fiberwise_of_maps_to
    (s := P) (t := W) (g := fun p => p.1 - p.2)
    (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    (fun p => if p.1 - p.2 ∈ L then (1 : ℝ) else 0)
  have hpair :
      (∑ x ∈ S, ∑ y ∈ S, if
        (QuotientAddGroup.mk' L) x = (QuotientAddGroup.mk' L) y then (1 : ℝ) else 0) =
        ∑ p ∈ P, if p.1 - p.2 ∈ L then (1 : ℝ) else 0 := by
    have hp := Finset.sum_product S S
      (fun p : V × V => if p.1 - p.2 ∈ L then (1 : ℝ) else 0)
    change (∑ p ∈ P, if p.1 - p.2 ∈ L then (1 : ℝ) else 0) =
      ∑ x ∈ S, ∑ y ∈ S, if x - y ∈ L then (1 : ℝ) else 0 at hp
    rw [hp]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    congr 1
    exact propext (QuotientAddGroup.eq_iff_sub_mem (N := L) (x := x) (y := y))
  rw [hpair, ← hsum]
  apply Finset.sum_congr rfl
  intro w hw
  have hinner :
      (∑ p ∈ P with p.1 - p.2 = w,
        if p.1 - p.2 ∈ L then (1 : ℝ) else 0) =
        if w ∈ L then (overlapCount S w : ℝ) else 0 := by
    calc
      _ = ∑ p ∈ P with p.1 - p.2 = w, if w ∈ L then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _ = _ := by
        rw [← card_pairs_sub_eq]
        split_ifs <;> simp [P]
  rw [hinner]
  rfl

/-- Grid points in an arbitrary rational box of full side length `R`, viewed
inside the grid group itself. -/
def gridBoxPoints {n : ℕ} (δ : ℚ) (a : Fin n → ℚ) (R : ℚ) :
    Finset (Grid.grid n δ) :=
  (Grid.boxPoints δ 0 a (fun i => a i + R)).subtype
    (fun x => x ∈ Grid.grid n δ)

@[simp] theorem mem_gridBoxPoints {n : ℕ} {δ R : ℚ} (hδ : 0 < δ)
    {a : Fin n → ℚ} {x : Grid.grid n δ} :
    x ∈ gridBoxPoints δ a R ↔ ∀ i, x.val i ∈ Set.Ico (a i) (a i + R) := by
  simp only [gridBoxPoints, Finset.mem_subtype, Grid.mem_boxPoints hδ,
    Grid.mem_translatedGrid, sub_zero, x.property, true_and]

theorem card_gridBoxPoints {n : ℕ} {δ : ℚ} (hδ : 0 < δ)
    (a : Fin n → ℚ) (m : ℕ) :
    (gridBoxPoints δ a (m * δ)).card = m ^ n := by
  unfold gridBoxPoints
  rw [Finset.card_subtype]
  have hf :
      (Grid.boxPoints δ 0 a (fun i => a i + m * δ)).filter
        (fun x => x ∈ Grid.grid n δ) = Grid.boxPoints δ 0 a (fun i => a i + m * δ) := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    have hx' := ((Grid.mem_boxPoints hδ).mp hx).1
    simpa using hx'
  rw [hf, Grid.card_boxPoints_uniform hδ]

/-- The actual finite correlation agrees with T04's geometric box
intersection, including every half-open boundary. -/
theorem overlapCount_gridBoxPoints {n : ℕ} {δ : ℚ} (hδ : 0 < δ)
    (a : Fin n → ℚ) (R : ℚ) (w : Grid.grid n δ) :
    overlapCount (gridBoxPoints δ a R) w =
      (Grid.boxOverlapPoints δ 0 a (fun _ => R) w).card := by
  unfold overlapCount
  apply Finset.card_bij (fun (x : Grid.grid n δ) _ => (x : Fin n → ℚ))
  · intro x hx
    obtain ⟨hx, hxw⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_inter.mpr
    constructor
    · exact (Grid.mem_boxPoints hδ).mpr ⟨by simpa using x.property, (mem_gridBoxPoints hδ).mp hx⟩
    · apply (Grid.mem_boxPoints hδ).mpr
      refine ⟨by simpa using x.property, ?_⟩
      intro i
      have h := ((mem_gridBoxPoints hδ).mp hxw) i
      change a i ≤ x.val i - w.val i ∧ x.val i - w.val i < a i + R at h
      constructor <;> linarith [h.1, h.2]
  · intro x hx y hy hxy
    exact Subtype.ext hxy
  · intro x hx
    obtain ⟨hx, hxw⟩ := Finset.mem_inter.mp hx
    obtain ⟨hgrid, hx⟩ := (Grid.mem_boxPoints hδ).mp hx
    let x' : Grid.grid n δ := ⟨x, (by simpa using hgrid)⟩
    refine ⟨x', Finset.mem_filter.mpr ⟨(mem_gridBoxPoints hδ).mpr hx, ?_⟩, rfl⟩
    apply (mem_gridBoxPoints hδ).mpr
    intro i
    have h := ((Grid.mem_boxPoints hδ).mp hxw).2 i
    change a i ≤ x i - w.val i ∧ x i - w.val i < a i + R
    constructor <;> linarith [h.1, h.2]

/-- The full product-of-tents identity for one grid displacement. -/
theorem overlapCount_gridBoxPoints_real {n : ℕ} {δ R : ℚ} (hδ : 0 < δ)
    (a : Fin n → ℚ) (m : ℕ) (hR : R = m * δ) (w : Grid.grid n δ) :
    (overlapCount (gridBoxPoints δ a R) w : ℝ) =
      (∏ i, tent (R : ℝ) (w.val i : ℝ)) / (δ : ℝ) ^ n := by
  rw [overlapCount_gridBoxPoints hδ]
  exact Grid.card_boxOverlapPoints_uniform_real hδ 0 a w m hR w.property

/-- Counting `a - z/2 + Γ` in the midpoint cube, by moving `z/2` to
the box. No grid-membership hypothesis is imposed on `z/2`. -/
def boxCount {n : ℕ} (B : RationalBasis n) (δ : ℚ)
    (z : Fin n → ℚ) (R : ℚ) (a : Grid.GridQuotient B δ) : ℕ :=
  fiberCount (gridBoxPoints δ (fun i => z i / 2 - R / 2) R)
    (Grid.classOf B δ) a

/-- Pointwise semantics of the finite set counted by `boxCount`. -/
theorem mem_boxCount_fiber {n : ℕ} (B : RationalBasis n)
    {δ : ℚ} (hδ : 0 < δ) (z : Fin n → ℚ) (R : ℚ)
    (a : Grid.GridQuotient B δ) (x : Grid.grid n δ) :
    x ∈ (gridBoxPoints δ (fun i => z i / 2 - R / 2) R).filter
      (fun x => Grid.classOf B δ x = a) ↔
      (fun i => x.val i - z i / 2) ∈ midpointCube R ∧ Grid.classOf B δ x = a := by
  rw [Finset.mem_filter, mem_gridBoxPoints hδ]
  apply and_congr_left
  intro ha
  constructor <;> intro hx i <;> have h := hx i
  · constructor <;> linarith [h.1, h.2]
  · constructor <;> linarith [h.1, h.2]

/-- Exact first moment for the actual rational lattice quotient. -/
theorem finiteAverage_boxCount {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (z : Fin n → ℚ)
    (m : ℕ) (hR : R = m * δ) :
    finiteAverage (fun a => (boxCount B δ z R a : ℝ)) =
      (R : ℝ) ^ n / covolume B := by
  unfold boxCount
  rw [finiteAverage_fiberCount]
  have hc := Grid.card_gridQuotient B hB δ hδ hgrid
  rw [Nat.card_eq_fintype_card] at hc
  rw [hc]
  subst R
  rw [card_gridBoxPoints hδ]
  push_cast
  rw [mul_pow]
  field_simp

/-- The lattice as indexed inside the grid is exactly the original rational
column lattice, whenever the latter is contained in the grid. -/
def gridLatticeEquiv {n : ℕ} (B : RationalBasis n) (δ : ℚ)
    (hgrid : latticeSubgroup B ≤ Grid.grid n δ) :
    Grid.latticeInGrid B δ ≃ latticeSubgroup B where
  toFun w := ⟨w.val.val, w.property⟩
  invFun w := ⟨⟨w.val, hgrid w.property⟩, w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact second moment, with the finite correlation normalization cancelled
against the proved determinant of the quotient. -/
theorem finiteAverage_boxCount_sq {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient B δ)] (z : Fin n → ℚ)
    (m : ℕ) (hR : R = m * δ) :
    finiteAverage (fun a => (boxCount B δ z R a : ℝ) ^ 2) =
      (1 / covolume B) *
        ∑' w : latticeSubgroup B, ∏ i, tent (R : ℝ) (w.val i : ℝ) := by
  unfold finiteAverage boxCount Grid.classOf
  rw [sum_fiberCount_sq_eq_tsum_overlap]
  simp_rw [overlapCount_gridBoxPoints_real hδ _ m hR]
  rw [tsum_div_const]
  have he := (gridLatticeEquiv B δ hgrid).tsum_eq
    (fun w : latticeSubgroup B => ∏ i, tent (R : ℝ) (w.val i : ℝ))
  change (∑' x : Grid.latticeInGrid B δ,
    ∏ i, tent (R : ℝ) (x.val.val i : ℝ)) = _ at he
  rw [he]
  have hc := Grid.card_gridQuotient B hB δ hδ hgrid
  rw [Nat.card_eq_fintype_card] at hc
  rw [hc]
  field_simp

end LinftySVP.Geometry
