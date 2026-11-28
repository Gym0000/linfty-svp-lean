import LinftySVP.Geometry.CubePacking

/-! # Locally finite separated sets and finite tent support

The separation condition is stated in real coordinates and includes equality at
the separation scale. No lattice, countability, or positive-dimension hypothesis
is needed.
-/

noncomputable section

open scoped BigOperators

namespace LinftySVP.Geometry

/-- Distinct points differ by at least `δ` in at least one coordinate. -/
def CubeSeparatedAt {ι : Type*} (δ : ℝ) (s : Set (ι → ℝ)) : Prop :=
  s.Pairwise (fun x y => ∃ i, δ ≤ |x i - y i|)

theorem CubeSeparatedAt.mono {ι : Type*} {δ : ℝ} {s t : Set (ι → ℝ)}
    (hs : CubeSeparatedAt δ s) (ht : t ⊆ s) : CubeSeparatedAt δ t :=
  fun _ hx _ hy hne => hs (ht hx) (ht hy) hne

private theorem floor_index_injective {ι : Type*} {δ : ℝ}
    {s : Set (ι → ℝ)} (hδ : 0 < δ) (hs : CubeSeparatedAt δ s) :
    Function.Injective (fun x : s => fun i => ⌊x.1 i / δ⌋) := by
  intro x y hxy
  apply Subtype.ext
  by_contra hne
  obtain ⟨i, hi⟩ := hs x.property y.property hne
  have heq : ⌊x.1 i / δ⌋ = ⌊y.1 i / δ⌋ := congrFun hxy i
  have hx : x.1 i / δ ∈ Set.Ico (⌊x.1 i / δ⌋ : ℝ) (⌊x.1 i / δ⌋ + 1) :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hy : y.1 i / δ ∈ Set.Ico (⌊x.1 i / δ⌋ : ℝ) (⌊x.1 i / δ⌋ + 1) := by
    rw [heq]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hlt := abs_sub_lt_one_of_mem_unit_Ico hx hy
  rw [← sub_div, abs_div, abs_of_pos hδ] at hlt
  exact (not_lt_of_ge hi) ((div_lt_one hδ).mp hlt)

/-- The portion of a positively separated set inside any closed coordinate box
is finite. The box may be empty and the coordinate type may have cardinal zero. -/
theorem CubeSeparatedAt.finite_inter_box {ι : Type*} [Fintype ι]
    {δ : ℝ} {s : Set (ι → ℝ)} (hs : CubeSeparatedAt δ s) (hδ : 0 < δ)
    (a b : ι → ℝ) :
    {x ∈ s | ∀ i, x i ∈ Set.Icc (a i) (b i)}.Finite := by
  classical
  let t := {x ∈ s | ∀ i, x i ∈ Set.Icc (a i) (b i)}
  have ht : CubeSeparatedAt δ t := hs.mono (fun _ hx => hx.1)
  let f : t → (ι → ℤ) := fun x i => ⌊x.1 i / δ⌋
  let boxes : Finset (ι → ℤ) :=
    Fintype.piFinset (fun i => Finset.Icc ⌊a i / δ⌋ ⌊b i / δ⌋)
  have hf : ∀ x : t, f x ∈ boxes := by
    intro x
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    exact ⟨Int.floor_mono ((div_le_div_iff_of_pos_right hδ).mpr (x.property.2 i).1),
      Int.floor_mono ((div_le_div_iff_of_pos_right hδ).mpr (x.property.2 i).2)⟩
  have : Finite t := Finite.of_injective
    (fun x : t => (⟨f x, hf x⟩ : boxes))
    (fun x y h => floor_index_injective hδ ht (congrArg Subtype.val h))
  exact Set.toFinite t

/-- In particular, every symmetric bounded box cuts out a finite set. -/
theorem CubeSeparatedAt.finite_inter_abs_le {ι : Type*} [Fintype ι]
    {δ : ℝ} {s : Set (ι → ℝ)} (hs : CubeSeparatedAt δ s) (hδ : 0 < δ)
    (R : ℝ) : {x ∈ s | ∀ i, |x i| ≤ R}.Finite := by
  simpa only [Set.mem_Icc, abs_le] using
    hs.finite_inter_box hδ (fun _ => -R) (fun _ => R)

/-- The tent is nonzero exactly in the open support interval, for every radius. -/
theorem tent_ne_zero_iff {R x : ℝ} : tent R x ≠ 0 ↔ |x| < R := by
  rw [tent, ne_eq, max_eq_right_iff, not_le, sub_pos]

/-- A product tent is nonzero exactly in its open support box. In dimension zero
both sides are true, since the empty product equals one. -/
theorem prod_tent_ne_zero_iff {ι : Type*} [Fintype ι] (R : ℝ) (x : ι → ℝ) :
    (∏ i, tent R (x i)) ≠ 0 ↔ ∀ i, |x i| < R := by
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, tent_ne_zero_iff]

/-- Positive separation proves finite support; this is not an extra hypothesis
on the set being packed. -/
theorem CubeSeparatedAt.finite_support_prod_tent {ι : Type*} [Fintype ι]
    {δ : ℝ} {s : Set (ι → ℝ)} (hs : CubeSeparatedAt δ s) (hδ : 0 < δ)
    (R : ℝ) : (Function.support (fun x : s => ∏ i, tent R (x.1 i))).Finite := by
  have hbox := hs.finite_inter_abs_le hδ R
  apply (hbox.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
  intro x hx
  exact ⟨x.property, fun i => ((prod_tent_ne_zero_iff R x.1).mp hx i).le⟩

/-- The infinite tent sum equals the finite sum over its exact nonzero support. -/
theorem CubeSeparatedAt.tsum_prod_tent_eq_sum {ι : Type*} [Fintype ι]
    {δ : ℝ} {s : Set (ι → ℝ)} (hs : CubeSeparatedAt δ s) (hδ : 0 < δ)
    (R : ℝ) :
    (∑' x : s, ∏ i, tent R (x.1 i)) =
      ∑ x ∈ (hs.finite_support_prod_tent hδ R).toFinset, ∏ i, tent R (x.1 i) := by
  classical
  apply tsum_eq_sum
  intro x hx
  simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hx

end LinftySVP.Geometry
