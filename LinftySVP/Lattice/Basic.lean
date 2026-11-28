import LinftySVP.Basic
import FastersvpLean.GDD26.Hermite

/-!
# Views of the rational column lattice

All views below use the existing `lattice B = B ℤⁿ`. The ordinary real Pi
space carries the infinity norm; the separately named Euclidean view is used
only to connect integer spans to Euclidean analysis.
-/

noncomputable section

namespace LinftySVP

variable {n : ℕ}

/-- Integer coordinates in the given column basis. -/
def latticeMap (B : RationalBasis n) : (Fin n → ℤ) →+ (Fin n → ℚ) where
  toFun z := B.mulVec (fun i => (z i : ℚ))
  map_zero' := by
    change B.mulVec 0 = 0
    exact Matrix.mulVec_zero B
  map_add' z w := by
    have h : (fun i => ((z + w) i : ℚ)) =
        (fun i => (z i : ℚ)) + (fun i => (w i : ℚ)) := by ext; simp
    rw [h, Matrix.mulVec_add]

@[simp] theorem latticeMap_apply (B : RationalBasis n) (z : Fin n → ℤ) :
    latticeMap B z = B.mulVec (fun i => (z i : ℚ)) := rfl

theorem mem_lattice_iff (B : RationalBasis n) (v : Fin n → ℚ) :
    v ∈ lattice B ↔ ∃ z : Fin n → ℤ, latticeMap B z = v := Iff.rfl

/-- The additive subgroup has exactly the original lattice as its carrier. -/
def latticeSubgroup (B : RationalBasis n) : AddSubgroup (Fin n → ℚ) :=
  (latticeMap B).range

@[simp] theorem zero_mem_lattice (B : RationalBasis n) : (0 : Fin n → ℚ) ∈ lattice B :=
  (latticeSubgroup B).zero_mem

theorem neg_mem_lattice {B : RationalBasis n} {v : Fin n → ℚ}
    (hv : v ∈ lattice B) : -v ∈ lattice B :=
  (latticeSubgroup B).neg_mem hv

theorem sub_mem_lattice {B : RationalBasis n} {v w : Fin n → ℚ}
    (hv : v ∈ lattice B) (hw : w ∈ lattice B) : v - w ∈ lattice B :=
  (latticeSubgroup B).sub_mem hv hw

/-- Fixed coordinatewise rational-to-real embedding. -/
def realEmbedding : (Fin n → ℚ) →+ (Fin n → ℝ) where
  toFun v i := (v i : ℝ)
  map_zero' := by ext; simp
  map_add' v w := by ext; simp

@[simp] theorem realEmbedding_apply (v : Fin n → ℚ) (i : Fin n) :
    realEmbedding v i = (v i : ℝ) := rfl

theorem realEmbedding_injective : Function.Injective (realEmbedding (n := n)) := by
  intro v w h
  funext i
  have hi : (v i : ℝ) = (w i : ℝ) := congrFun h i
  exact_mod_cast hi

@[simp] theorem realEmbedding_eq_zero_iff (v : Fin n → ℚ) :
    realEmbedding v = 0 ↔ v = 0 :=
  map_eq_zero_iff realEmbedding realEmbedding_injective

/-- This is the Pi (infinity) norm, not the Euclidean norm. -/
@[simp] theorem norm_realEmbedding (v : Fin n → ℚ) :
    ‖realEmbedding v‖ = infNorm v := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (infNorm_nonneg v)).mpr
    intro i
    exact abs_coord_le_infNorm v i
  · apply (infNorm_le_iff (norm_nonneg _)).mpr
    intro i
    exact norm_le_pi_norm (realEmbedding v) i

/-- The same lattice as an integer submodule of rational coordinates. -/
def latticeModule (B : RationalBasis n) : Submodule ℤ (Fin n → ℚ) :=
  (latticeSubgroup B).toIntSubmodule

@[simp] theorem mem_latticeModule (B : RationalBasis n) (v : Fin n → ℚ) :
    v ∈ latticeModule B ↔ v ∈ lattice B := Iff.rfl

/-- The same lattice embedded in real Pi coordinates. -/
def realLattice (B : RationalBasis n) : Submodule ℤ (Fin n → ℝ) :=
  (latticeModule B).map realEmbedding.toIntLinearMap

theorem mem_realLattice_iff (B : RationalBasis n) (x : Fin n → ℝ) :
    x ∈ realLattice B ↔ ∃ v ∈ lattice B, realEmbedding v = x := Iff.rfl

@[simp] theorem realEmbedding_mem_realLattice_iff (B : RationalBasis n) (v : Fin n → ℚ) :
    realEmbedding v ∈ realLattice B ↔ v ∈ lattice B := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact realEmbedding_injective h ▸ hw
  · intro hv
    exact ⟨v, hv, rfl⟩

def realBasis (B : RationalBasis n) : Matrix (Fin n) (Fin n) ℝ :=
  B.map (algebraMap ℚ ℝ)

@[simp] theorem realEmbedding_latticeMap (B : RationalBasis n) (z : Fin n → ℤ) :
    realEmbedding (latticeMap B z) = (realBasis B).mulVec (fun i => (z i : ℝ)) := by
  ext i
  simp [latticeMap, realEmbedding, realBasis, Matrix.mulVec, dotProduct]

theorem latticeMap_eq_sum (B : RationalBasis n) (z : Fin n → ℤ) :
    latticeMap B z = ∑ j, z j • FasterSVP.GDD26.col B j := by
  ext i
  simp [latticeMap, FasterSVP.GDD26.col, Matrix.mulVec, dotProduct, mul_comm]

theorem latticeModule_eq_span (B : RationalBasis n) :
    latticeModule B = Submodule.span ℤ (Set.range (FasterSVP.GDD26.col B)) := by
  ext v
  rw [mem_latticeModule, mem_lattice_iff, Submodule.mem_span_range_iff_exists_fun]
  simp only [latticeMap_eq_sum]

theorem realLattice_eq_span (B : RationalBasis n) :
    realLattice B = Submodule.span ℤ
      (Set.range (fun j => realEmbedding (FasterSVP.GDD26.col B j))) := by
  rw [realLattice, latticeModule_eq_span, Submodule.map_span]
  congr 1
  exact Set.range_comp _ _ |>.symm

/-- Euclidean embedding, definitionally compatible with the fixed reuse snapshot. -/
def euclideanEmbedding : (Fin n → ℚ) →+ EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toAddEquiv.toAddMonoidHom.comp realEmbedding

def euclideanLattice (B : RationalBasis n) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (latticeModule B).map euclideanEmbedding.toIntLinearMap

/-- Absolute determinant (the full-dimensional covolume notation). -/
def covolume (B : RationalBasis n) : ℝ := |(B.det : ℝ)|

@[simp] theorem covolume_nonneg (B : RationalBasis n) : 0 ≤ covolume B := abs_nonneg _

theorem covolume_pos {B : RationalBasis n} (hB : B.det ≠ 0) : 0 < covolume B := by
  apply abs_pos.mpr
  exact_mod_cast hB

@[simp] theorem det_realBasis (B : RationalBasis n) : (realBasis B).det = (B.det : ℝ) :=
  (Rat.cast_det B).symm

/-- A genuine real basis with exactly the embedded rational columns. -/
def realVectorBasis (B : RationalBasis n) (hB : B.det ≠ 0) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).map
    (Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin n)) (realBasis B)
      (isUnit_iff_ne_zero.mpr (by rw [det_realBasis]; exact_mod_cast hB)))

@[simp] theorem realVectorBasis_apply (B : RationalBasis n) (hB : B.det ≠ 0)
    (j i : Fin n) : realVectorBasis B hB j i = (B i j : ℝ) := by
  change Matrix.toLin (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
    (realBasis B) ((Pi.basisFun ℝ (Fin n)) j) i = _
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply, Pi.basisFun_apply,
    Matrix.mulVec_single_one]
  rfl

theorem realLattice_eq_span_basis (B : RationalBasis n) (hB : B.det ≠ 0) :
    realLattice B = Submodule.span ℤ (Set.range (realVectorBasis B hB)) := by
  have hc : (fun j => realEmbedding (FasterSVP.GDD26.col B j)) = realVectorBasis B hB := by
    funext j i
    exact (realVectorBasis_apply B hB j i).symm
  rw [realLattice_eq_span, hc]

/-- Supply `Fact (B.det ≠ 0)` locally to use Mathlib's discrete-lattice API. -/
instance realLattice_discrete (B : RationalBasis n) [hB : Fact (B.det ≠ 0)] :
    DiscreteTopology (realLattice B) := by
  rw [realLattice_eq_span_basis B hB.out]
  infer_instance

instance realLattice_isZLattice (B : RationalBasis n) [hB : Fact (B.det ≠ 0)] :
    IsZLattice ℝ (realLattice B) := by
  constructor
  rw [realLattice_eq_span_basis B hB.out]
  exact ZSpan.span_top _

theorem realLattice_covolume (B : RationalBasis n) (hB : B.det ≠ 0) :
    ZLattice.covolume (realLattice B) = covolume B := by
  rw [realLattice_eq_span_basis B hB,
    ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZSpan.isAddFundamentalDomain (realVectorBasis B hB) MeasureTheory.volume),
    ZSpan.volume_real_fundamentalDomain]
  have hmatrix : Matrix.of (realVectorBasis B hB) = (realBasis B).transpose := by
    ext i j
    exact realVectorBasis_apply B hB i j
  rw [hmatrix, Matrix.det_transpose, det_realBasis]
  rfl

/-- Changing the ambient norm does not change the embedded lattice coordinates. -/
theorem euclideanLattice_eq_comap (B : RationalBasis n) :
    euclideanLattice B = ZLattice.comap ℝ (realLattice B)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toLinearMap := by
  ext x
  change (∃ v ∈ lattice B, euclideanEmbedding v = x) ↔
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)) x ∈ realLattice B
  rw [mem_realLattice_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).injective h

instance euclideanLattice_discrete (B : RationalBasis n) [Fact (B.det ≠ 0)] :
    DiscreteTopology (euclideanLattice B) := by
  rw [euclideanLattice_eq_comap]
  infer_instance

instance euclideanLattice_isZLattice (B : RationalBasis n) [Fact (B.det ≠ 0)] :
    IsZLattice ℝ (euclideanLattice B) := by
  constructor
  have h := IsZLattice.span_top (K := ℝ) (L := ZLattice.comap ℝ (realLattice B)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toLinearMap)
  rwa [← euclideanLattice_eq_comap] at h

theorem euclideanLattice_covolume (B : RationalBasis n) (hB : B.det ≠ 0) :
    ZLattice.covolume (euclideanLattice B) = covolume B := by
  let : Fact (B.det ≠ 0) := ⟨hB⟩
  rw [euclideanLattice_eq_comap,
    ZLattice.covolume_comap (realLattice B) MeasureTheory.volume MeasureTheory.volume
      (e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
      (PiLp.volume_preserving_ofLp (Fin n))]
  exact realLattice_covolume B hB

end LinftySVP
