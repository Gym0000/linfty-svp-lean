import LinftySVP.Lattice.Basic
import LinftySVP.Analysis.BoxWeights
import FastersvpLean.GFH26a
import FastersvpLean.GFH26a_Dual

/-!
# The concrete rank-one rational superlattice

The sampled vector is an integer lift of a vector over `ZMod p`.  Changing the
lift does not change the subgroup.  In particular the mathematical definition
below is the column lattice of `[pI | u]`, scaled by `B/p`.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

namespace LinftySVP.Superlattice

open scoped BigOperators

variable {n p : ℕ}

/-- The actual rational vector `B u / p`. -/
def generator (B : RationalBasis n) (p : ℕ) (u : Fin n → ℤ) : Fin n → ℚ :=
  (p : ℚ)⁻¹ • latticeMap B u

/-- The paper's `Γ = L + ℤ(Bu/p)`, as a rational additive subgroup. -/
def superlattice (B : RationalBasis n) (p : ℕ) (u : Fin n → ℤ) :
    AddSubgroup (Fin n → ℚ) :=
  latticeSubgroup B ⊔ AddSubgroup.zmultiples (generator B p u)

theorem lattice_le_superlattice (B : RationalBasis n) (p : ℕ) (u : Fin n → ℤ) :
    latticeSubgroup B ≤ superlattice B p u := le_sup_left

theorem generator_mem (B : RationalBasis n) (p : ℕ) (u : Fin n → ℤ) :
    generator B p u ∈ superlattice B p u :=
  show _ ∈ latticeSubgroup B ⊔ AddSubgroup.zmultiples _ from
    le_sup_right (α := AddSubgroup (Fin n → ℚ)) (AddSubgroup.mem_zmultiples _)

theorem mem_superlattice_iff (B : RationalBasis n) (p : ℕ)
    (u : Fin n → ℤ) (v : Fin n → ℚ) :
    v ∈ superlattice B p u ↔ ∃ z : Fin n → ℤ, ∃ k : ℤ,
      v = latticeMap B z + k • generator B p u := by
  rw [superlattice, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨a, ⟨z, rfl⟩, b, ⟨k, rfl⟩, rfl⟩
    exact ⟨z, k, rfl⟩
  · rintro ⟨z, k, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, _, ⟨k, rfl⟩, rfl⟩

/-- The integer-coordinate `[pI | u]` description, including both factors `1/p`. -/
theorem mem_superlattice_iff_integer_columns (B : RationalBasis n) (hp : p ≠ 0)
    (u : Fin n → ℤ) (v : Fin n → ℚ) :
    v ∈ superlattice B p u ↔ ∃ z : Fin n → ℤ, ∃ k : ℤ,
      v = (p : ℚ)⁻¹ • latticeMap B (p • z + k • u) := by
  rw [mem_superlattice_iff]
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have he (z : Fin n → ℤ) (k : ℤ) :
      (p : ℚ)⁻¹ • latticeMap B (p • z + k • u) =
        latticeMap B z + k • generator B p u := by
    rw [map_add, map_nsmul, map_zsmul, smul_add]
    rw [← Nat.cast_smul_eq_nsmul ℚ p, smul_smul, inv_mul_cancel₀ hp', one_smul]
    rw [smul_comm]
    rfl
  constructor <;> rintro ⟨z, k, rfl⟩ <;> exact ⟨z, k, by rw [he]⟩

theorem generator_add_p_mul (B : RationalBasis n) (hp : p ≠ 0)
    (u w : Fin n → ℤ) :
    generator B p (u + p • w) = generator B p u + latticeMap B w := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  unfold generator
  rw [map_add, map_nsmul, smul_add, ← Nat.cast_smul_eq_nsmul ℚ p,
    smul_smul, inv_mul_cancel₀ hp', one_smul]

/-- Integer lifts of the same finite-field sample produce the same lattice. -/
theorem superlattice_add_p_mul (B : RationalBasis n) (hp : p ≠ 0)
    (u w : Fin n → ℤ) :
    superlattice B p (u + p • w) = superlattice B p u := by
  apply le_antisymm
  · apply sup_le le_sup_left
    rw [AddSubgroup.zmultiples_le, generator_add_p_mul B hp]
    exact (superlattice B p u).add_mem (generator_mem B p u)
      (lattice_le_superlattice B p u ⟨w, rfl⟩)
  · apply sup_le le_sup_left
    rw [AddSubgroup.zmultiples_le]
    have h := generator_mem B p (u + p • w)
    rw [generator_add_p_mul B hp] at h
    simpa only [add_sub_cancel_right, superlattice] using (superlattice B p (u + p • w)).sub_mem h
      (lattice_le_superlattice B p _ ⟨w, rfl⟩)

theorem superlattice_eq_of_red_eq [Fact p.Prime] (B : RationalBasis n)
    (u v : Fin n → ℤ) (h : GFH26a.red (p := p) u = GFH26a.red v) :
    superlattice B p u = superlattice B p v := by
  have hd : u - v ∈ GFH26a.pL (p := p) := by
    change GFH26a.red (p := p) (u - v) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨w, hw⟩ := (GFH26a.mem_pL_iff _).mp hd
  have he : u = v + p • w := by rw [hw]; abel
  rw [he, superlattice_add_p_mul B (Fact.out : p.Prime).ne_zero]

/-- Dot product identifies vectors and finite-field linear functionals. -/
def dotFunctionalEquiv (n p : ℕ) :
    GFH26a.V n p ≃ₗ[ZMod p] GFH26a.Dual n p :=
  dotProductEquiv (ZMod p) (Fin n)

@[simp] theorem dotFunctionalEquiv_apply (u z : GFH26a.V n p) :
    dotFunctionalEquiv n p u z = dotProduct z u := by
  simp [dotFunctionalEquiv, dotProduct_comm]

/-- The random dual coordinate subgroup uses precisely orthogonality to `u`. -/
def coordinateKernel [Fact p.Prime] (u : GFH26a.V n p) :
    AddSubgroup (Fin n → ℤ) := GFH26a.M (dotFunctionalEquiv n p u)

@[simp] theorem mem_coordinateKernel [Fact p.Prime]
    (u : GFH26a.V n p) (z : Fin n → ℤ) :
    z ∈ coordinateKernel u ↔ dotProduct (GFH26a.red z) u = 0 := by
  change dotFunctionalEquiv n p u (GFH26a.red z) = 0 ↔ _
  rw [dotFunctionalEquiv_apply]

theorem p_smul_generator (B : RationalBasis n) (hp : p ≠ 0) (u : Fin n → ℤ) :
    p • generator B p u = latticeMap B u := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [← Nat.cast_smul_eq_nsmul ℚ p, generator, smul_smul,
    mul_inv_cancel₀ hp', one_smul]

theorem latticeMap_injective (B : RationalBasis n) (hB : B.det ≠ 0) :
    Function.Injective (latticeMap B) := by
  intro x y h
  have h' := Matrix.mulVec_injective_of_det_ne_zero hB h
  ext i
  exact_mod_cast congrFun h' i

theorem generator_not_mem_lattice [Fact p.Prime] (B : RationalBasis n)
    (hB : B.det ≠ 0) (u : Fin n → ℤ) (hu : GFH26a.red (p := p) u ≠ 0) :
    generator B p u ∉ latticeSubgroup B := by
  rintro ⟨z, hz⟩
  apply hu
  have he : p • z = u := latticeMap_injective B hB (by
    rw [map_nsmul, hz, p_smul_generator B (Fact.out : p.Prime).ne_zero])
  rw [← he]
  ext i
  simp [GFH26a.red, nsmul_eq_mul]

/-- The concrete primal index is exactly `p` for every nonzero sample. -/
theorem superlattice_relIndex [Fact p.Prime] (B : RationalBasis n)
    (hB : B.det ≠ 0) (u : Fin n → ℤ) (hu : GFH26a.red (p := p) u ≠ 0) :
    (latticeSubgroup B).relIndex (superlattice B p u) = p := by
  let q := QuotientAddGroup.mk' (latticeSubgroup B)
  have hpq : p • q (generator B p u) = 0 := by
    rw [← map_nsmul, p_smul_generator B (Fact.out : p.Prime).ne_zero]
    have hm : latticeMap B u ∈ latticeSubgroup B := ⟨u, rfl⟩
    have hk : latticeMap B u ∈ q.ker := by simpa only [q, QuotientAddGroup.ker_mk'] using hm
    exact hk
  have hnq : q (generator B p u) ≠ 0 := by
    intro h
    have hk : generator B p u ∈ q.ker := h
    exact generator_not_mem_lattice B hB u hu (by simpa only [q, QuotientAddGroup.ker_mk'] using hk)
  rw [superlattice, AddSubgroup.relIndex_sup_left]
  have hi := AddSubgroup.relIndex_ker (AddSubgroup.zmultiples (generator B p u)) q
  simpa only [q, QuotientAddGroup.ker_mk', AddMonoidHom.map_zmultiples,
    Nat.card_zmultiples, addOrderOf_eq_prime hpq hnq] using hi

/-- The same concrete superlattice in the Euclidean ambient space used by the
reuse library's dual and covolume API. -/
def euclideanSuperlattice (B : RationalBasis n) (p : ℕ) (u : Fin n → ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (superlattice B p u).toIntSubmodule.map euclideanEmbedding.toIntLinearMap

theorem euclideanEmbedding_injective :
    Function.Injective (euclideanEmbedding (n := n)) := by
  intro v w h
  exact realEmbedding_injective
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.injective h)

theorem mem_euclideanSuperlattice_iff (B : RationalBasis n) (p : ℕ)
    (u : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ euclideanSuperlattice B p u ↔ ∃ z : Fin n → ℤ, ∃ k : ℤ,
      x = euclideanEmbedding (latticeMap B z) + k • euclideanEmbedding (generator B p u) := by
  change (∃ v ∈ superlattice B p u, euclideanEmbedding v = x) ↔ _
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨z, k, rfl⟩ := (mem_superlattice_iff B p u v).mp hv
    exact ⟨z, k, by rw [map_add, map_zsmul]⟩
  · rintro ⟨z, k, rfl⟩
    exact ⟨_, (mem_superlattice_iff B p u _).mpr ⟨z, k, rfl⟩,
      by rw [map_add, map_zsmul]⟩

theorem euclideanLattice_le (B : RationalBasis n) (p : ℕ) (u : Fin n → ℤ) :
    euclideanLattice B ≤ euclideanSuperlattice B p u := by
  rintro x ⟨v, hv, rfl⟩
  exact ⟨v, lattice_le_superlattice B p u hv, rfl⟩

theorem p_smul_mem_euclideanLattice (B : RationalBasis n) (hp : p ≠ 0)
    (u : Fin n → ℤ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ euclideanSuperlattice B p u) : p • x ∈ euclideanLattice B := by
  obtain ⟨z, k, rfl⟩ := (mem_euclideanSuperlattice_iff B p u x).mp hx
  have hg : p • euclideanEmbedding (generator B p u) =
      euclideanEmbedding (latticeMap B u) := by
    rw [← map_nsmul, p_smul_generator B hp]
  rw [smul_add, smul_comm p k, hg,
    ← map_nsmul, ← map_zsmul, ← map_add]
  exact ⟨_, ⟨p • z + k • u, by rw [map_add, map_nsmul, map_zsmul]⟩, rfl⟩

theorem euclideanSuperlattice_discrete (B : RationalBasis n) (hB : B.det ≠ 0)
    (hp : p ≠ 0) (u : Fin n → ℤ) :
    DiscreteTopology (euclideanSuperlattice B p u) := by
  let : Fact (B.det ≠ 0) := ⟨hB⟩
  let f : euclideanSuperlattice B p u → euclideanLattice B :=
    fun x => ⟨p • x.1, p_smul_mem_euclideanLattice B hp u x.2⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · apply Continuous.subtype_mk
    exact continuous_const_smul p |>.comp continuous_subtype_val
  · intro x y h
    apply Subtype.ext
    have he : p • x.1 = p • y.1 := congrArg Subtype.val h
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    rw [← Nat.cast_smul_eq_nsmul ℝ p, ← Nat.cast_smul_eq_nsmul ℝ p] at he
    exact (smul_right_injective _ hp') he

theorem euclideanSuperlattice_isZLattice (B : RationalBasis n) (hB : B.det ≠ 0)
    (hp : p ≠ 0) (u : Fin n → ℤ) :
    letI := euclideanSuperlattice_discrete B hB hp u
    IsZLattice ℝ (euclideanSuperlattice B p u) := by
  let : Fact (B.det ≠ 0) := ⟨hB⟩
  let := euclideanSuperlattice_discrete B hB hp u
  exact ⟨eq_top_iff.mpr (by
    rw [← IsZLattice.span_top (K := ℝ) (L := euclideanLattice B)]
    exact Submodule.span_mono (euclideanLattice_le B p u))⟩

theorem euclideanSuperlattice_relIndex [Fact p.Prime] (B : RationalBasis n)
    (hB : B.det ≠ 0) (u : Fin n → ℤ) (hu : GFH26a.red (p := p) u ≠ 0) :
    (euclideanLattice B).toAddSubgroup.relIndex
      (euclideanSuperlattice B p u).toAddSubgroup = p := by
  change ((latticeSubgroup B).map euclideanEmbedding).relIndex
    ((superlattice B p u).map euclideanEmbedding) = p
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ euclideanEmbedding_injective]
  exact superlattice_relIndex B hB u hu

/-- The covolume is fixed before sampling `u`; no desired index or determinant
identity is assumed. -/
theorem euclideanSuperlattice_covolume [Fact p.Prime] (B : RationalBasis n)
    (hB : B.det ≠ 0) (u : Fin n → ℤ) (hu : GFH26a.red (p := p) u ≠ 0) :
    ZLattice.covolume (euclideanSuperlattice B p u) = covolume B / (p : ℝ) := by
  let : Fact (B.det ≠ 0) := ⟨hB⟩
  let hp := (Fact.out : p.Prime).ne_zero
  let := euclideanSuperlattice_discrete B hB hp u
  let := euclideanSuperlattice_isZLattice B hB hp u
  have he := GFH26a.EuclideanDual.covolume_eq_index_mul
    (euclideanLattice B) (euclideanSuperlattice B p u)
    (euclideanLattice_le B p u) (euclideanSuperlattice_relIndex B hB u hu)
  rw [euclideanLattice_covolume B hB] at he
  exact (eq_div_iff (by exact_mod_cast hp)).mpr (by linarith [he])

/-- Integer dual coordinates are the pairings with the given rational columns.
This predicate uses the existing concrete Euclidean dual, not a new dual-lattice
definition. -/
def HasDualCoordinates (B : RationalBasis n) (y : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ℤ) : Prop :=
  ∀ i, inner ℝ y (euclideanEmbedding (FasterSVP.GDD26.col B i)) = (z i : ℝ)

theorem pairing_latticeMap (B : RationalBasis n) (y : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ℤ) (hz : HasDualCoordinates B y z) (x : Fin n → ℤ) :
    inner ℝ y (euclideanEmbedding (latticeMap B x)) = ((dotProduct z x : ℤ) : ℝ) := by
  rw [latticeMap_eq_sum, map_sum, inner_sum]
  change ∀ i, _ at hz
  simp only [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, hz,
    dotProduct, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem mem_dual_euclideanLattice_iff (B : RationalBasis n)
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ GFH26a.EuclideanDual.dual (euclideanLattice B) ↔
      ∃ z : Fin n → ℤ, HasDualCoordinates B y z := by
  constructor
  · intro hy
    have hc (i : Fin n) : ∃ a : ℤ,
        (a : ℝ) = inner ℝ y (euclideanEmbedding (FasterSVP.GDD26.col B i)) := by
      apply Submodule.mem_one.mp
      exact hy _ ⟨_, (latticeModule_eq_span B ▸
        Submodule.subset_span (Set.mem_range_self i)), rfl⟩
    choose z hz using hc
    exact ⟨z, fun i => (hz i).symm⟩
  · rintro ⟨z, hz⟩ v ⟨v, ⟨x, rfl⟩, rfl⟩
    change inner ℝ y (euclideanEmbedding (latticeMap B x)) ∈ (1 : Submodule ℤ ℝ)
    rw [pairing_latticeMap B y z hz]
    exact Submodule.mem_one.mpr ⟨_, rfl⟩

theorem euclideanEmbedding_rat_smul (a : ℚ) (v : Fin n → ℚ) :
    euclideanEmbedding (a • v) = (a : ℝ) • euclideanEmbedding v := by
  ext i
  simp [euclideanEmbedding, realEmbedding]

/-- Being integral on `Γ` means being integral on `L` and on its new generator. -/
theorem mem_dual_euclideanSuperlattice_iff (B : RationalBasis n) (p : ℕ)
    (u : Fin n → ℤ) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ GFH26a.EuclideanDual.dual (euclideanSuperlattice B p u) ↔
      y ∈ GFH26a.EuclideanDual.dual (euclideanLattice B) ∧
      inner ℝ y (euclideanEmbedding (generator B p u)) ∈ (1 : Submodule ℤ ℝ) := by
  constructor
  · intro hy
    refine ⟨GFH26a.EuclideanDual.dual_antitone (euclideanLattice_le B p u) hy, ?_⟩
    exact hy _ ⟨_, generator_mem B p u, rfl⟩
  · rintro ⟨hy, hg⟩ x hx
    obtain ⟨z, k, rfl⟩ := (mem_euclideanSuperlattice_iff B p u x).mp hx
    change inner ℝ y (_ + _) ∈ (1 : Submodule ℤ ℝ)
    rw [inner_add_right, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right]
    exact (1 : Submodule ℤ ℝ).add_mem (hy _ ⟨_, ⟨z, rfl⟩, rfl⟩)
      (by simpa only [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul] using
        (1 : Submodule ℤ ℝ).smul_mem k hg)

/-- The actual Euclidean dual of `Γ` is exactly the modulo-`p` orthogonal
coordinate model. No dual-coordinate equivalence or desired conclusion is a
hypothesis. -/
theorem mem_dual_superlattice_iff_orthogonal [Fact p.Prime] (B : RationalBasis n)
    (u : Fin n → ℤ) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ GFH26a.EuclideanDual.dual (euclideanSuperlattice B p u) ↔
      ∃ z : Fin n → ℤ, HasDualCoordinates B y z ∧
        z ∈ coordinateKernel (GFH26a.red (p := p) u) := by
  rw [mem_dual_euclideanSuperlattice_iff, mem_dual_euclideanLattice_iff]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key (z : Fin n → ℤ) (hz : HasDualCoordinates B y z) :
      inner ℝ y (euclideanEmbedding (generator B p u)) ∈ (1 : Submodule ℤ ℝ) ↔
        z ∈ coordinateKernel (GFH26a.red (p := p) u) := by
    rw [generator, euclideanEmbedding_rat_smul, inner_smul_right,
      pairing_latticeMap B y z hz]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    rw [Submodule.mem_one, mem_coordinateKernel]
    have hc : dotProduct (GFH26a.red (p := p) z) (GFH26a.red (p := p) u) =
        ((dotProduct z u : ℤ) : ZMod p) := by simp [dotProduct, GFH26a.red]
    rw [hc, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      change (k : ℝ) = _ at hk
      refine ⟨k, ?_⟩
      have he : ((dotProduct z u : ℤ) : ℝ) = p * k := by
        calc
          _ = (p : ℝ) * ((p : ℝ)⁻¹ * ((dotProduct z u : ℤ) : ℝ)) := by field_simp
          _ = _ := by rw [← hk]
      exact_mod_cast he
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      change (k : ℝ) = _
      rw [hk, Int.cast_mul, Int.cast_natCast, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  constructor
  · rintro ⟨⟨z, hz⟩, hg⟩
    exact ⟨z, hz, (key z hz).mp hg⟩
  · rintro ⟨z, hz, hk⟩
    exact ⟨⟨z, hz⟩, (key z hz).mpr hk⟩

/-- A canonical integer lift of the finite-field sample. -/
def sampleLift (u : GFH26a.V n p) : Fin n → ℤ := fun i => (u i).val

@[simp] theorem red_sampleLift [Fact p.Prime] (u : GFH26a.V n p) :
    GFH26a.red (sampleLift u) = u := by
  ext i
  simp [GFH26a.red, sampleLift]

theorem sample_covolume [Fact p.Prime] (B : RationalBasis n) (hB : B.det ≠ 0)
    (u : GFH26a.V n p) (hu : u ≠ 0) :
    ZLattice.covolume (euclideanSuperlattice B p (sampleLift u)) =
      covolume B / (p : ℝ) :=
  euclideanSuperlattice_covolume B hB _ (by simpa using hu)

/-- The Euclidean real basis corresponding to the existing rational columns. -/
def euclideanVectorBasis (B : RationalBasis n) (hB : B.det ≠ 0) :
    Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (realVectorBasis B hB).map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

@[simp] theorem euclideanVectorBasis_apply (B : RationalBasis n) (hB : B.det ≠ 0)
    (i : Fin n) :
    euclideanVectorBasis B hB i = euclideanEmbedding (FasterSVP.GDD26.col B i) := by
  ext j
  exact realVectorBasis_apply B hB i j

private theorem inner_nondegenerate (n : ℕ) :
    (innerₗ (EuclideanSpace ℝ (Fin n))).Nondegenerate := by
  constructor <;> intro x hx <;> exact inner_self_eq_zero.mp (hx x)

/-- The dual basis is obtained from Mathlib's nondegenerate bilinear-form API. -/
def euclideanDualBasis (B : RationalBasis n) (hB : B.det ≠ 0) :
    Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.BilinForm.dualBasis (innerₗ _) (inner_nondegenerate n)
    (euclideanVectorBasis B hB)

/-- Concrete dual vector with the specified integer coordinates. -/
def dualCoordinateMap (B : RationalBasis n) (hB : B.det ≠ 0) :
    (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) where
  toFun z := ∑ i, z i • euclideanDualBasis B hB i
  map_zero' := by simp
  map_add' z w := by simp [add_smul, Finset.sum_add_distrib]

theorem hasDualCoordinates_dualCoordinateMap (B : RationalBasis n) (hB : B.det ≠ 0)
    (z : Fin n → ℤ) : HasDualCoordinates B (dualCoordinateMap B hB z) z := by
  intro j
  change inner ℝ (∑ i, z i • euclideanDualBasis B hB i)
    (euclideanEmbedding (FasterSVP.GDD26.col B j)) = _
  rw [← euclideanVectorBasis_apply B hB j, sum_inner]
  simp only [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left]
  simp only [euclideanDualBasis, ← innerₗ_apply_apply,
    LinearMap.BilinForm.apply_dualBasis_left, mul_ite, mul_one, mul_zero]
  simp

theorem HasDualCoordinates.unique (B : RationalBasis n) (hB : B.det ≠ 0)
    {y y' : EuclideanSpace ℝ (Fin n)} {z : Fin n → ℤ}
    (hy : HasDualCoordinates B y z) (hy' : HasDualCoordinates B y' z) : y = y' := by
  have hc : ∀ i, inner ℝ y (euclideanVectorBasis B hB i) =
      inner ℝ y' (euclideanVectorBasis B hB i) := by
    intro i
    rw [euclideanVectorBasis_apply, hy i, hy' i]
  have hall (x : EuclideanSpace ℝ (Fin n)) : inner ℝ y x = inner ℝ y' x := by
    rw [← (euclideanVectorBasis B hB).sum_repr x, inner_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_right, inner_smul_right, hc i]
  have he : inner ℝ (y - y') (y - y') = 0 := by
    rw [inner_sub_left, hall (y - y'), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

theorem dualCoordinateMap_injective (B : RationalBasis n) (hB : B.det ≠ 0) :
    Function.Injective (dualCoordinateMap B hB) := by
  intro z w h
  have hz := hasDualCoordinates_dualCoordinateMap B hB z
  have hw := hasDualCoordinates_dualCoordinateMap B hB w
  ext i
  have he : (z i : ℝ) = (w i : ℝ) := by rw [← hz i, ← hw i, h]
  exact_mod_cast he

theorem mem_dual_superlattice_dualCoordinateMap_iff [Fact p.Prime]
    (B : RationalBasis n) (hB : B.det ≠ 0) (u z : Fin n → ℤ) :
    dualCoordinateMap B hB z ∈ GFH26a.EuclideanDual.dual (euclideanSuperlattice B p u) ↔
      z ∈ coordinateKernel (GFH26a.red (p := p) u) := by
  rw [mem_dual_superlattice_iff_orthogonal]
  constructor
  · rintro ⟨w, hw, hk⟩
    have he : w = z := by
      ext i
      have hi := hw i
      rw [hasDualCoordinates_dualCoordinateMap B hB z i] at hi
      exact_mod_cast hi.symm
    simpa [he] using hk
  · intro hz
    exact ⟨z, hasDualCoordinates_dualCoordinateMap B hB z, hz⟩

/-- Integer coordinates give an additive equivalence onto the actual `L*`. -/
def dualCoordinateEquiv (B : RationalBasis n) (hB : B.det ≠ 0) :
    (Fin n → ℤ) ≃+ GFH26a.EuclideanDual.dual (euclideanLattice B) := by
  let f : (Fin n → ℤ) →+ GFH26a.EuclideanDual.dual (euclideanLattice B) :=
    { toFun := fun z => ⟨dualCoordinateMap B hB z,
        (mem_dual_euclideanLattice_iff B _).mpr
          ⟨z, hasDualCoordinates_dualCoordinateMap B hB z⟩⟩
      map_zero' := by apply Subtype.ext; exact map_zero _
      map_add' := fun z w => by apply Subtype.ext; exact map_add _ z w }
  apply AddEquiv.ofBijective f
  constructor
  · intro z w h
    exact dualCoordinateMap_injective B hB (congrArg Subtype.val h)
  · intro y
    obtain ⟨z, hz⟩ := (mem_dual_euclideanLattice_iff B y).mp y.2
    refine ⟨z, ?_⟩
    apply Subtype.ext
    exact HasDualCoordinates.unique B hB
      (hasDualCoordinates_dualCoordinateMap B hB z) hz

@[simp] theorem dualCoordinateEquiv_apply (B : RationalBasis n) (hB : B.det ≠ 0)
    (z : Fin n → ℤ) :
    (dualCoordinateEquiv B hB z : EuclideanSpace ℝ (Fin n)) = dualCoordinateMap B hB z := rfl

/-- Kernel coordinates identify the random-kernel model with the actual `Γ*`. -/
def kernelDualEquiv [Fact p.Prime] (B : RationalBasis n) (hB : B.det ≠ 0)
    (u : Fin n → ℤ) :
    coordinateKernel (GFH26a.red (p := p) u) ≃+
      GFH26a.EuclideanDual.dual (euclideanSuperlattice B p u) := by
  let f : coordinateKernel (GFH26a.red (p := p) u) →+
      GFH26a.EuclideanDual.dual (euclideanSuperlattice B p u) :=
    { toFun := fun z => ⟨dualCoordinateMap B hB z.1,
        (mem_dual_superlattice_dualCoordinateMap_iff B hB u z.1).mpr z.2⟩
      map_zero' := by apply Subtype.ext; exact map_zero _
      map_add' := fun z w => by apply Subtype.ext; exact map_add _ z.1 w.1 }
  apply AddEquiv.ofBijective f
  constructor
  · intro z w h
    apply Subtype.ext
    exact dualCoordinateMap_injective B hB (congrArg Subtype.val h)
  · intro y
    obtain ⟨z, hz, hk⟩ := (mem_dual_superlattice_iff_orthogonal B u y).mp y.2
    refine ⟨⟨z, hk⟩, ?_⟩
    apply Subtype.ext
    exact HasDualCoordinates.unique B hB
      (hasDualCoordinates_dualCoordinateMap B hB z) hz

@[simp] theorem kernelDualEquiv_apply [Fact p.Prime] (B : RationalBasis n)
    (hB : B.det ≠ 0) (u : Fin n → ℤ)
    (z : coordinateKernel (GFH26a.red (p := p) u)) :
    (kernelDualEquiv B hB u z : EuclideanSpace ℝ (Fin n)) = dualCoordinateMap B hB z.1 := rfl

/-- The forced coordinate subgroup is exactly the image of multiplication by
`p`, with no lost multiplicity or zero term. -/
def pCoordinatesEquiv [Fact p.Prime] :
    (Fin n → ℤ) ≃+ GFH26a.pL (n := n) (p := p) := by
  let f : (Fin n → ℤ) →+ GFH26a.pL (n := n) (p := p) :=
    { toFun := fun z => ⟨p • z, (GFH26a.mem_pL_iff _).mpr ⟨z, rfl⟩⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun z w => by apply Subtype.ext; exact smul_add p z w }
  apply AddEquiv.ofBijective f
  constructor
  · intro z w h
    ext i
    have he := congrFun (congrArg Subtype.val h) i
    change p • z i = p • w i at he
    simpa only [Pi.smul_apply, nsmul_eq_mul, mul_right_inj'
      (show (p : ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)] using he
  · intro z
    obtain ⟨w, hw⟩ := (GFH26a.mem_pL_iff z.1).mp z.2
    exact ⟨w, Subtype.ext hw⟩

@[simp] theorem pCoordinatesEquiv_apply [Fact p.Prime] (z : Fin n → ℤ) :
    (pCoordinatesEquiv (p := p) z : Fin n → ℤ) = p • z := rfl

theorem inner_euclideanEmbedding (v w : Fin n → ℚ) :
    inner ℝ (euclideanEmbedding v) (euclideanEmbedding w) =
      ((dotProduct v w : ℚ) : ℝ) := by
  simp [euclideanEmbedding, realEmbedding, EuclideanSpace.inner_toLp_toLp,
    dotProduct, mul_comm]

/-- The bilinear dual-basis construction is exactly T03's rational inverse
transpose coordinate map. -/
theorem dualCoordinateMap_eq_analysis (B : RationalBasis n) (hB : B.det ≠ 0)
    (z : Fin n → ℤ) :
    dualCoordinateMap B hB z = euclideanEmbedding (latticeMap (Analysis.dualBasis B) z) := by
  apply HasDualCoordinates.unique B hB (hasDualCoordinates_dualCoordinateMap B hB z)
  intro i
  have hi : latticeMap B (Pi.single i 1) = FasterSVP.GDD26.col B i := by
    ext j
    simp [latticeMap, Matrix.mulVec, dotProduct, FasterSVP.GDD26.col, Pi.single_apply]
  rw [← hi, inner_euclideanEmbedding, Analysis.dual_pairing_latticeMap B hB]
  simp [Pi.single_apply]

theorem ofLp_dualCoordinateMap (B : RationalBasis n) (hB : B.det ≠ 0)
    (z : Fin n → ℤ) :
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (dualCoordinateMap B hB z) =
      Analysis.dualCoordinate B z := by
  rw [dualCoordinateMap_eq_analysis]
  rfl

end LinftySVP.Superlattice
