import LinftySVP.Superlattice.Construction

/-!
# Scalar labels for the concrete quotient `Γ/L`

The mathematical quotient uses the actual subgroups from `Construction`.
The scalar formula recovers `p B⁻¹ g` by rational arithmetic and keeps only one
element of `ZMod p`. The computable definitions do not enumerate the quotient.
-/

namespace LinftySVP.Superlattice

variable {n p : ℕ}

/-- A computable rational inverse formula. Its equality with Mathlib's inverse
is proved below; no choice of coordinates or solution is hidden here. -/
def labelInverse (B : RationalBasis n) : RationalBasis n :=
  B.det⁻¹ • B.adjugate

theorem labelInverse_eq (B : RationalBasis n) : labelInverse B = B⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

/-- The exact rational vector `p B⁻¹ g`. -/
def scaledLabelCoordinates (B : RationalBasis n) (p : ℕ) (g : Fin n → ℚ) :
    Fin n → ℚ :=
  (p : ℚ) • (labelInverse B).mulVec g

/-- Extract the integer numerators. On `Γ` the denominators are proved to be
one, so this is actual integer-coordinate recovery. -/
def integerLabelCoordinates (B : RationalBasis n) (p : ℕ) (g : Fin n → ℚ) :
    Fin n → ℤ :=
  fun i => (scaledLabelCoordinates B p g i).num

theorem scaledLabelCoordinates_integer_columns (B : RationalBasis n)
    (hB : B.det ≠ 0) (hp : p ≠ 0) (a : Fin n → ℤ) :
    scaledLabelCoordinates B p ((p : ℚ)⁻¹ • latticeMap B a) =
      fun i => (a i : ℚ) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  unfold scaledLabelCoordinates
  rw [labelInverse_eq, Matrix.mulVec_smul, latticeMap_apply,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
    Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hp', one_smul]

theorem integerLabelCoordinates_integer_columns (B : RationalBasis n)
    (hB : B.det ≠ 0) (hp : p ≠ 0) (a : Fin n → ℤ) :
    integerLabelCoordinates B p ((p : ℚ)⁻¹ • latticeMap B a) = a := by
  unfold integerLabelCoordinates
  rw [scaledLabelCoordinates_integer_columns B hB hp]
  simp

/-- The recovered vector is integral, including its canonical denominator. -/
theorem labelCoordinates_integral (B : RationalBasis n) (hB : B.det ≠ 0)
    (hp : p ≠ 0) (u : Fin n → ℤ) {g : Fin n → ℚ}
    (hg : g ∈ superlattice B p u) :
    (∀ i, (scaledLabelCoordinates B p g i).den = 1) ∧
      scaledLabelCoordinates B p g =
        fun i => (integerLabelCoordinates B p g i : ℚ) := by
  obtain ⟨z, k, rfl⟩ := (mem_superlattice_iff_integer_columns B hp u g).mp hg
  rw [scaledLabelCoordinates_integer_columns B hB hp,
    integerLabelCoordinates_integer_columns B hB hp]
  exact ⟨by intro i; exact Rat.den_intCast _, rfl⟩

/-- The executable one-field-element formula. Validity requires the selected
coordinate to be nonzero, as discharged by `labelCoordinate?_valid`. -/
def scalarLabel (B : RationalBasis n) (p : ℕ) (u : Fin n → ℤ) (j : Fin n)
    (g : Fin n → ℚ) : ZMod p :=
  (integerLabelCoordinates B p g j : ZMod p) * (u j : ZMod p)⁻¹

theorem scalarLabel_integer_columns [Fact p.Prime] (B : RationalBasis n)
    (hB : B.det ≠ 0) (u z : Fin n → ℤ) (j : Fin n)
    (hj : (u j : ZMod p) ≠ 0) (k : ℤ) :
    scalarLabel B p u j ((p : ℚ)⁻¹ • latticeMap B (p • z + k • u)) =
      (k : ZMod p) := by
  unfold scalarLabel
  rw [integerLabelCoordinates_integer_columns B hB (Fact.out : p.Prime).ne_zero]
  simp [Pi.add_apply, nsmul_eq_mul, zsmul_eq_mul, hj]

/-- Reduction of `p B⁻¹g` lies on the sampled one-dimensional line, and the
scalar label is exactly its coefficient. -/
theorem red_integerLabelCoordinates [Fact p.Prime] (B : RationalBasis n)
    (hB : B.det ≠ 0) (u : Fin n → ℤ) (j : Fin n)
    (hj : (u j : ZMod p) ≠ 0) {g : Fin n → ℚ}
    (hg : g ∈ superlattice B p u) :
    GFH26a.red (p := p) (integerLabelCoordinates B p g) =
      scalarLabel B p u j g • GFH26a.red (p := p) u := by
  obtain ⟨z, k, rfl⟩ := (mem_superlattice_iff_integer_columns B
    (Fact.out : p.Prime).ne_zero u g).mp hg
  rw [scalarLabel_integer_columns B hB u z j hj,
    integerLabelCoordinates_integer_columns B hB (Fact.out : p.Prime).ne_zero]
  ext i
  simp [GFH26a.red, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, zsmul_eq_mul]

theorem reconstruct_labelCoordinates (B : RationalBasis n) (hB : B.det ≠ 0)
    (hp : p ≠ 0) (u : Fin n → ℤ) {g : Fin n → ℚ}
    (hg : g ∈ superlattice B p u) :
    g = (p : ℚ)⁻¹ • latticeMap B (integerLabelCoordinates B p g) := by
  obtain ⟨z, k, rfl⟩ := (mem_superlattice_iff_integer_columns B hp u g).mp hg
  rw [integerLabelCoordinates_integer_columns B hB hp]

theorem integerLabelCoordinates_latticeMap (B : RationalBasis n)
    (hB : B.det ≠ 0) (hp : p ≠ 0) (z : Fin n → ℤ) :
    integerLabelCoordinates B p (latticeMap B z) = p • z := by
  have he : latticeMap B z = (p : ℚ)⁻¹ • latticeMap B (p • z) := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ p, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hp), one_smul]
  rw [he, integerLabelCoordinates_integer_columns B hB hp]

theorem integerLabelCoordinates_add (B : RationalBasis n) (hB : B.det ≠ 0)
    (hp : p ≠ 0) (u : Fin n → ℤ) {g h : Fin n → ℚ}
    (hg : g ∈ superlattice B p u) (hh : h ∈ superlattice B p u) :
    integerLabelCoordinates B p (g + h) =
      integerLabelCoordinates B p g + integerLabelCoordinates B p h := by
  have hh' := (labelCoordinates_integral B hB hp u hh).2
  have ha := (labelCoordinates_integral B hB hp u
    ((superlattice B p u).add_mem hg hh)).2
  have he : scaledLabelCoordinates B p (g + h) =
      scaledLabelCoordinates B p g + scaledLabelCoordinates B p h := by
    simp [scaledLabelCoordinates, Matrix.mulVec_add, smul_add]
  rw [ha, (labelCoordinates_integral B hB hp u hg).2, hh'] at he
  ext i
  have hi := congrFun he i
  simp only [Pi.add_apply] at hi ⊢
  exact_mod_cast hi

theorem scalarLabel_add [Fact p.Prime] (B : RationalBasis n) (hB : B.det ≠ 0)
    (u : Fin n → ℤ) (j : Fin n) {g h : Fin n → ℚ}
    (hg : g ∈ superlattice B p u) (hh : h ∈ superlattice B p u) :
    scalarLabel B p u j (g + h) = scalarLabel B p u j g + scalarLabel B p u j h := by
  unfold scalarLabel
  rw [integerLabelCoordinates_add B hB (Fact.out : p.Prime).ne_zero u hg hh]
  simp [add_mul]

/-- The scalar is zero precisely on the original lattice. No final membership
check is used as a substitute for completeness of the label. -/
theorem scalarLabel_eq_zero_iff [Fact p.Prime] (B : RationalBasis n)
    (hB : B.det ≠ 0) (u : Fin n → ℤ) (j : Fin n)
    (hj : (u j : ZMod p) ≠ 0) {g : Fin n → ℚ}
    (hg : g ∈ superlattice B p u) :
    scalarLabel B p u j g = 0 ↔ g ∈ lattice B := by
  constructor
  · intro he
    have hr := red_integerLabelCoordinates B hB u j hj hg
    rw [he, zero_smul] at hr
    have hm : integerLabelCoordinates B p g ∈ GFH26a.pL (p := p) := hr
    obtain ⟨z, hz⟩ := (GFH26a.mem_pL_iff _).mp hm
    rw [reconstruct_labelCoordinates B hB (Fact.out : p.Prime).ne_zero u hg, ← hz]
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ p, smul_smul,
      inv_mul_cancel₀ hp', one_smul]
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    change scalarLabel B p u j (latticeMap B z) = 0
    unfold scalarLabel
    rw [integerLabelCoordinates_latticeMap B hB (Fact.out : p.Prime).ne_zero]
    simp

/-- The finite-domain homomorphism used to descend the executable scalar
formula to the genuine quotient. -/
def scalarLabelHom [Fact p.Prime] (B : RationalBasis n) (hB : B.det ≠ 0)
    (u : Fin n → ℤ) (j : Fin n) : superlattice B p u →+ ZMod p where
  toFun g := scalarLabel B p u j g.1
  map_zero' := by simp [scalarLabel, integerLabelCoordinates, scaledLabelCoordinates]
  map_add' g h := scalarLabel_add B hB u j g.2 h.2

theorem scalarLabel_eq_iff [Fact p.Prime] (B : RationalBasis n)
    (hB : B.det ≠ 0) (u : Fin n → ℤ) (j : Fin n)
    (hj : (u j : ZMod p) ≠ 0) {g h : Fin n → ℚ}
    (hg : g ∈ superlattice B p u) (hh : h ∈ superlattice B p u) :
    scalarLabel B p u j g = scalarLabel B p u j h ↔ g - h ∈ lattice B := by
  let f := scalarLabelHom (p := p) B hB u j
  have he : scalarLabel B p u j (g - h) =
      scalarLabel B p u j g - scalarLabel B p u j h :=
    map_sub f ⟨g, hg⟩ ⟨h, hh⟩
  rw [← sub_eq_zero, ← he]
  exact scalarLabel_eq_zero_iff B hB u j hj ((superlattice B p u).sub_mem hg hh)

/-- The stored scalar of the same rooted entry. -/
def rootScalarLabel (B : RationalBasis n) (p : ℕ) (u : Fin n → ℤ)
    (j : Fin n) (z x : Fin n → ℚ) : ZMod p :=
  scalarLabel B p u j (x - z)

theorem rootScalarLabel_eq_iff [Fact p.Prime] (B : RationalBasis n)
    (hB : B.det ≠ 0) (u : Fin n → ℤ) (j : Fin n)
    (hj : (u j : ZMod p) ≠ 0) (z x y : Fin n → ℚ)
    (hx : x - z ∈ superlattice B p u) (hy : y - z ∈ superlattice B p u) :
    rootScalarLabel B p u j z x = rootScalarLabel B p u j z y ↔
      x - y ∈ lattice B := by
  rw [rootScalarLabel, rootScalarLabel, scalarLabel_eq_iff B hB u j hj hx hy]
  rw [show (x - z) - (y - z) = x - y by abel]

end LinftySVP.Superlattice
