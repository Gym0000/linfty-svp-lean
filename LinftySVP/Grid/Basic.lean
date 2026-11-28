import LinftySVP.Basic

/-! # Rational grids and their arbitrary translates

`grid1 δ` and `grid n δ` are the additive subgroups δℤ and δℤⁿ.
The definitions allow every rational δ; parameterization is injective when
δ ≠ 0, and interval counting requires δ > 0. Translations are unrestricted:
in particular, a midpoint translation need not itself be a grid vector.
-/

noncomputable section

namespace LinftySVP.Grid

/-- The point of a translated one-dimensional grid with integer index `k`. -/
def point (δ t : ℚ) (k : ℤ) : ℚ := t + δ * k

/-- The one-dimensional rational grid δℤ. -/
def grid1 (δ : ℚ) : AddSubgroup ℚ where
  carrier := {x | ∃ k : ℤ, δ * k = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, by push_cast; ring⟩
  neg_mem' := by
    rintro x ⟨k, rfl⟩
    exact ⟨-k, by push_cast; ring⟩

/-- The n-dimensional grid, using the same rational coordinate space as `lattice`. -/
def grid (n : ℕ) (δ : ℚ) : AddSubgroup (Fin n → ℚ) where
  carrier := {x | ∀ i, x i ∈ grid1 δ}
  zero_mem' := fun _ => (grid1 δ).zero_mem
  add_mem' := fun hx hy i => (grid1 δ).add_mem (hx i) (hy i)
  neg_mem' := fun hx i => (grid1 δ).neg_mem (hx i)

/-- Coordinate parameterization of an arbitrary translate of δℤⁿ. -/
def pointND {n : ℕ} (δ : ℚ) (t : Fin n → ℚ) (k : Fin n → ℤ) : Fin n → ℚ :=
  fun i => point δ (t i) (k i)

def translatedGrid1 (δ t : ℚ) : Set ℚ := Set.range (point δ t)

def translatedGrid {n : ℕ} (δ : ℚ) (t : Fin n → ℚ) : Set (Fin n → ℚ) :=
  Set.range (pointND δ t)

@[simp] theorem mem_grid1 {δ x : ℚ} : x ∈ grid1 δ ↔ ∃ k : ℤ, δ * k = x := Iff.rfl

@[simp] theorem mem_grid {n : ℕ} {δ : ℚ} {x : Fin n → ℚ} :
    x ∈ grid n δ ↔ ∀ i, x i ∈ grid1 δ := Iff.rfl

theorem mem_grid_iff {n : ℕ} {δ : ℚ} {x : Fin n → ℚ} :
    x ∈ grid n δ ↔ ∃ k : Fin n → ℤ, ∀ i, δ * k i = x i := by
  simp only [mem_grid, mem_grid1]
  exact Classical.skolem

theorem point_injective {δ : ℚ} (hδ : δ ≠ 0) (t : ℚ) :
    Function.Injective (point δ t) := by
  intro k l h
  have : (k : ℚ) = l := mul_left_cancel₀ hδ (add_left_cancel h)
  exact_mod_cast this

@[simp] theorem mem_translatedGrid1 {δ t x : ℚ} :
    x ∈ translatedGrid1 δ t ↔ x - t ∈ grid1 δ := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [point]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by dsimp [point]; linarith⟩

@[simp] theorem mem_translatedGrid {n : ℕ} {δ : ℚ} {t x : Fin n → ℚ} :
    x ∈ translatedGrid δ t ↔ x - t ∈ grid n δ := by
  constructor
  · rintro ⟨k, rfl⟩ i
    exact ⟨k i, by simp [pointND, point]⟩
  · intro h
    obtain ⟨k, hk⟩ := mem_grid_iff.mp h
    refine ⟨k, ?_⟩
    funext i
    dsimp [pointND, point]
    have := hk i
    change δ * (k i : ℚ) = x i - t i at this
    linarith

theorem mem_translatedGrid_iff {n : ℕ} {δ : ℚ} {t x : Fin n → ℚ} :
    x ∈ translatedGrid δ t ↔ ∀ i, x i ∈ translatedGrid1 δ (t i) := by
  simp only [mem_translatedGrid, mem_grid, mem_translatedGrid1, Pi.sub_apply]

end LinftySVP.Grid
