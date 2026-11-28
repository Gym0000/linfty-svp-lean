import LinftySVP.Grid.Quotient

/-!
# Half-open rational fundamental cells

Rounding happens in the actual column-basis coordinates. It gives both the
unique decomposition with any prescribed offset and a complete set of grid
coset representatives in every translated half-open cell.
-/

noncomputable section

namespace LinftySVP.Grid

variable {n : ℕ}

/-- Coordinates in the given rational column basis. -/
def basisCoordinates (B : RationalBasis n) (hB : B.det ≠ 0) :
    (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) := (rationalVectorBasis B hB).equivFun

theorem latticeMap_eq_sum_basis (B : RationalBasis n) (hB : B.det ≠ 0)
    (z : Fin n → ℤ) :
    latticeMap B z = ∑ i, (z i : ℚ) • rationalVectorBasis B hB i := by
  rw [latticeMap_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  ext i
  simp [FasterSVP.GDD26.col]

@[simp] theorem basisCoordinates_latticeMap (B : RationalBasis n) (hB : B.det ≠ 0)
    (z : Fin n → ℤ) :
    basisCoordinates B hB (latticeMap B z) = fun i => (z i : ℚ) := by
  rw [latticeMap_eq_sum_basis B hB]
  ext i
  simp [basisCoordinates, Module.Basis.equivFun_apply, Finsupp.single_apply]

/-- The full half-open parallelepiped: all basis coordinates lie in `[0,1)`. -/
def fundamentalCell (B : RationalBasis n) (hB : B.det ≠ 0) : Set (Fin n → ℚ) :=
  {p | ∀ i, 0 ≤ basisCoordinates B hB p i ∧ basisCoordinates B hB p i < 1}

/-- Integer floor of each basis coordinate. -/
def floorCoordinates (B : RationalBasis n) (hB : B.det ≠ 0) (x : Fin n → ℚ) :
    Fin n → ℤ := fun i => ⌊basisCoordinates B hB x i⌋

/-- Lattice part obtained by coordinatewise floor rounding. -/
def floorLatticePart (B : RationalBasis n) (hB : B.det ≠ 0) (x : Fin n → ℚ) :
    Fin n → ℚ := latticeMap B (floorCoordinates B hB x)

theorem floorLatticePart_mem (B : RationalBasis n) (hB : B.det ≠ 0)
    (x : Fin n → ℚ) : floorLatticePart B hB x ∈ lattice B :=
  ⟨floorCoordinates B hB x, rfl⟩

theorem sub_floorLatticePart_mem (B : RationalBasis n) (hB : B.det ≠ 0)
    (x : Fin n → ℚ) : x - floorLatticePart B hB x ∈ fundamentalCell B hB := by
  intro i
  simp only [map_sub, floorLatticePart, basisCoordinates_latticeMap, Pi.sub_apply]
  change 0 ≤ basisCoordinates B hB x i - ⌊basisCoordinates B hB x i⌋ ∧
    basisCoordinates B hB x i - ⌊basisCoordinates B hB x i⌋ < 1
  constructor <;> linarith [Int.floor_le (basisCoordinates B hB x i),
    Int.lt_floor_add_one (basisCoordinates B hB x i)]

theorem floorLatticePart_eq_of_cell (B : RationalBasis n) (hB : B.det ≠ 0)
    (x : Fin n → ℚ) {y : Fin n → ℚ} (hy : y ∈ lattice B)
    (hp : x - y ∈ fundamentalCell B hB) : floorLatticePart B hB x = y := by
  obtain ⟨z, rfl⟩ := hy
  change x - latticeMap B z ∈ fundamentalCell B hB at hp
  have hz : floorCoordinates B hB x = z := by
    funext i
    apply Int.floor_eq_iff.mpr
    have hi := hp i
    simp only [map_sub, basisCoordinates_latticeMap, Pi.sub_apply] at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  simp [floorLatticePart, hz]

/-- Floor rounding to the prescribed coset `c + Γ`. The offset is unrestricted. -/
def floorCosetPart (B : RationalBasis n) (hB : B.det ≠ 0)
    (c x : Fin n → ℚ) : Fin n → ℚ := c + floorLatticePart B hB (x - c)

theorem floorCosetPart_sub_mem (B : RationalBasis n) (hB : B.det ≠ 0)
    (c x : Fin n → ℚ) : floorCosetPart B hB c x - c ∈ lattice B := by
  simpa [floorCosetPart] using floorLatticePart_mem B hB (x - c)

theorem sub_floorCosetPart_mem (B : RationalBasis n) (hB : B.det ≠ 0)
    (c x : Fin n → ℚ) : x - floorCosetPart B hB c x ∈ fundamentalCell B hB := by
  simpa [floorCosetPart, sub_add_eq_sub_sub, sub_sub_sub_comm] using
    sub_floorLatticePart_mem B hB (x - c)

/-- The decomposition remains unique with any prescribed rational offset. -/
theorem existsUnique_coset_decomposition (B : RationalBasis n) (hB : B.det ≠ 0)
    (c x : Fin n → ℚ) :
    ∃! y : Fin n → ℚ, y - c ∈ lattice B ∧ x - y ∈ fundamentalCell B hB := by
  refine ⟨floorCosetPart B hB c x,
    ⟨floorCosetPart_sub_mem B hB c x, sub_floorCosetPart_mem B hB c x⟩, ?_⟩
  intro y hy
  have h := floorLatticePart_eq_of_cell B hB (x - c) hy.1
    (by simpa only [sub_sub_sub_cancel_right] using hy.2)
  dsimp [floorCosetPart]
  rw [h]
  abel

/-- Floor rounding to a prescribed grid coset stays in the grid. -/
def floorCosetPoint (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hgrid : latticeSubgroup B ≤ grid n δ) (c x : grid n δ) : grid n δ :=
  ⟨floorCosetPart B hB c x,
    (grid n δ).add_mem c.2 (hgrid (floorLatticePart_mem B hB _))⟩

theorem existsUnique_grid_coset_decomposition (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hgrid : latticeSubgroup B ≤ grid n δ) (c x : grid n δ) :
    ∃! y : grid n δ, classOf B δ y = classOf B δ c ∧
      (x : Fin n → ℚ) - y ∈ fundamentalCell B hB := by
  refine ⟨floorCosetPoint B hB δ hgrid c x, ?_, ?_⟩
  · exact ⟨(classOf_eq_iff B δ _ _).mpr (floorCosetPart_sub_mem B hB c x),
      sub_floorCosetPart_mem B hB c x⟩
  · intro y hy
    apply Subtype.ext
    have hu := existsUnique_coset_decomposition B hB (c : Fin n → ℚ) x
    have hm : (y : Fin n → ℚ) - c ∈ lattice B :=
      (classOf_eq_iff B δ y c).mp hy.1
    have hf := hu.unique ⟨hm, hy.2⟩
      ⟨floorCosetPart_sub_mem B hB c x, sub_floorCosetPart_mem B hB c x⟩
    exact hf

theorem cell_unique_mod_lattice (B : RationalBasis n) (hB : B.det ≠ 0)
    {p q : Fin n → ℚ} (hp : p ∈ fundamentalCell B hB)
    (hq : q ∈ fundamentalCell B hB) (hpq : p - q ∈ lattice B) : p = q := by
  have h1 := floorLatticePart_eq_of_cell B hB p hpq (by simpa using hq)
  rw [floorLatticePart_eq_of_cell B hB p (zero_mem_lattice B) (by simpa using hp)] at h1
  exact sub_eq_zero.mp h1.symm

/-- Grid points of the translated complete half-open fundamental cell `y + P`. -/
def cellGridPoints (B : RationalBasis n) (hB : B.det ≠ 0) (δ : ℚ)
    (y : Fin n → ℚ) := {x : grid n δ // (x : Fin n → ℚ) - y ∈ fundamentalCell B hB}

/-- Every quotient class has exactly one representative in each translated cell. -/
theorem cellGridPoints_classOf_bijective (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hgrid : latticeSubgroup B ≤ grid n δ) (y : Fin n → ℚ) :
    Function.Bijective (fun x : cellGridPoints B hB δ y => classOf B δ x.1) := by
  constructor
  · intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    have h := cell_unique_mod_lattice B hB p.2 q.2
      (by simpa only [sub_sub_sub_cancel_right] using (classOf_eq_iff B δ p.1 q.1).mp hpq)
    simpa using congrArg (fun v => v + y) h
  · intro c
    obtain ⟨x, rfl⟩ := classOf_surjective B δ c
    let l := floorLatticePart B hB ((x : Fin n → ℚ) - y)
    have hl : l ∈ lattice B := floorLatticePart_mem B hB _
    let p : grid n δ := ⟨(x : Fin n → ℚ) - l, (grid n δ).sub_mem x.2 (hgrid hl)⟩
    have hp : (p : Fin n → ℚ) - y ∈ fundamentalCell B hB := by
      dsimp [p, l]
      convert sub_floorLatticePart_mem B hB ((x : Fin n → ℚ) - y) using 1
      abel
    refine ⟨⟨p, hp⟩, ?_⟩
    apply (classOf_eq_iff B δ _ _).mpr
    simpa [p] using neg_mem_lattice hl

/-- The representative bijection is mathematical; no enumeration algorithm is asserted. -/
def cellGridPointsEquiv (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hgrid : latticeSubgroup B ≤ grid n δ) (y : Fin n → ℚ) :
    cellGridPoints B hB δ y ≃ GridQuotient B δ :=
  Equiv.ofBijective _ (cellGridPoints_classOf_bijective B hB δ hgrid y)

theorem card_cellGridPoints (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hgrid : latticeSubgroup B ≤ grid n δ) (y : Fin n → ℚ) :
    Nat.card (cellGridPoints B hB δ y) = Nat.card (GridQuotient B δ) :=
  Nat.card_congr (cellGridPointsEquiv B hB δ hgrid y)

theorem card_cellGridPoints_eq (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ grid n δ)
    (y : Fin n → ℚ) :
    (Nat.card (cellGridPoints B hB δ y) : ℝ) = covolume B / (δ : ℝ) ^ n := by
  rw [card_cellGridPoints B hB δ hgrid y, card_gridQuotient B hB δ hδ hgrid]

end LinftySVP.Grid
