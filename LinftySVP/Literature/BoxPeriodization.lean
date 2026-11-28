import LinftySVP.Analysis.BoxWeights

/-!
# L6: the standard box-periodisation input

Source: the paper's §4.1, the standard periodisation/Parseval calculation in the
proof of Lemma 4.1 (`lem:parseval`).  The fields below state the standard mean,
full-spectrum Parseval identity and autocorrelation identity, before removing
zero frequency.  Lemmas that use them take the structure as an explicit
hypothesis, so it is never an axiom.  The structure is proved as
`boxPeriodization_holds` in `LinftySVP/Layered/Proofs/BoxPeriodization/Theorem.lean`.

The input is restricted to full-rank rational column lattices, positive full
side length, Lebesgue measure on the half-open basis fundamental domain divided
by its actual covolume, a finite pointwise periodisation, and integrable first
and second moments.  Thus neither a divergent real `tsum` nor a Schwartz-only
Poisson theorem is used for a box indicator.  No finite-grid, packing, random
superlattice, or algorithmic assertion is a field of this structure.
-/

noncomputable section

namespace LinftySVP.Analysis

open MeasureTheory

variable {n : ℕ}

/-- The real half-open box of full side length `R`. -/
def realMidpointBox (R : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, -(R / 2) ≤ x i ∧ x i < R / 2}

/-- Periodisation of the indicator: the number of points of `t + Bℤⁿ` in the box. -/
def boxPeriodization (B : RationalBasis n) (R : ℝ) (t : Fin n → ℝ) : ℝ :=
  by
    classical
    exact ∑' w : lattice B, if t + realEmbedding w.1 ∈ realMidpointBox R then 1 else 0

/-- The actual half-open parallelepiped of the public real column basis. -/
def boxFundamentalDomain (B : RationalBasis n) (hB : B.det ≠ 0) : Set (Fin n → ℝ) :=
  ZSpan.fundamentalDomain (realVectorBasis B hB)

theorem volume_boxFundamentalDomain (B : RationalBasis n) (hB : B.det ≠ 0) :
    volume (boxFundamentalDomain B hB) = ENNReal.ofReal (covolume B) := by
  rw [boxFundamentalDomain, ZSpan.volume_fundamentalDomain]
  have hm : Matrix.of (realVectorBasis B hB) = (realBasis B).transpose := by
    ext i j
    exact realVectorBasis_apply B hB i j
  rw [hm, Matrix.det_transpose, det_realBasis]
  rfl

/-- Uniform measure modulo the lattice: normalized Lebesgue measure on the basis domain. -/
def boxFundamentalMeasure (B : RationalBasis n) (hB : B.det ≠ 0) :
    Measure (Fin n → ℝ) :=
  (ENNReal.ofReal (covolume B))⁻¹ • volume.restrict (boxFundamentalDomain B hB)

instance boxFundamentalMeasure_isProbabilityMeasure
    (B : RationalBasis n) (hB : B.det ≠ 0) :
    IsProbabilityMeasure (boxFundamentalMeasure B hB) where
  measure_univ := by
    simp only [boxFundamentalMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, volume_boxFundamentalDomain]
    exact ENNReal.inv_mul_cancel (by simp [covolume_pos hB]) ENNReal.ofReal_ne_top

/-- The normalized mean, using the same actual covolume as the fundamental measure. -/
def boxMean (B : RationalBasis n) (R : ℝ) : ℝ := R ^ n / covolume B

theorem boxMean_pos (B : RationalBasis n) (hB : B.det ≠ 0) {R : ℝ} (hR : 0 < R) :
    0 < boxMean B R := div_pos (pow_pos hR _) (covolume_pos hB)

/-- Centered second moment under the explicitly normalized fundamental-domain law. -/
def boxVariance (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) : ℝ :=
  ∫ t, (boxPeriodization B R t - boxMean B R) ^ 2 ∂boxFundamentalMeasure B hB

end LinftySVP.Analysis

namespace LinftySVP.Literature

open MeasureTheory Analysis

/-- Approved L6 input, at the standard periodisation/Parseval boundary.

Each field is the corresponding standard analytical assertion in the fixed
source's Lemma 4.1 proof, not the project's finite-grid or packing conclusions.
`frequency_summable` is the convergence conclusion of L² Parseval; it is not
inferred from the default value of a divergent real `tsum`.
-/
structure BoxPeriodization : Prop where
  /-- Local finiteness of a compactly supported indicator on a full-rank lattice. -/
  finite_support : ∀ {n : ℕ} (B : RationalBasis n) (_hB : B.det ≠ 0)
      (R : ℝ) (_hR : 0 < R) (t : Fin n → ℝ),
    {w : lattice B | t + realEmbedding w.1 ∈ realMidpointBox R}.Finite
  /-- Bounded periodisation on the basis parallelepiped, hence first-moment integrability. -/
  integrable : ∀ {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
      (R : ℝ) (_hR : 0 < R),
    Integrable (boxPeriodization B R) (boxFundamentalMeasure B hB)
  /-- The L² requirement, stated explicitly as integrability of the real square. -/
  square_integrable : ∀ {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
      (R : ℝ) (_hR : 0 < R),
    Integrable (fun t => boxPeriodization B R t ^ 2) (boxFundamentalMeasure B hB)
  /-- Unfolding the periodisation under normalized fundamental-domain measure. -/
  mean : ∀ {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
      (R : ℝ) (_hR : 0 < R),
    (∫ t, boxPeriodization B R t ∂boxFundamentalMeasure B hB) = boxMean B R
  /-- Finiteness of the full nonnegative squared Fourier-coefficient series. -/
  frequency_summable : ∀ {n : ℕ} (B : RationalBasis n) (_hB : B.det ≠ 0)
      (R : ℝ) (_hR : 0 < R),
    Summable (fun ξ : lattice (dualBasis B) => sincWeight R (realEmbedding ξ.1))
  /-- L² Parseval with the box Fourier transform in the normalized sinc convention. -/
  parseval : ∀ {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
      (R : ℝ) (_hR : 0 < R),
    (∫ t, boxPeriodization B R t ^ 2 ∂boxFundamentalMeasure B hB) =
      boxMean B R ^ 2 *
        ∑' ξ : lattice (dualBasis B), sincWeight R (realEmbedding ξ.1)
  /-- Expanding the square and unfolding, with overlap volume equal to the tent product.
  `HasSum` records the permitted sum/integral interchange and convergence together. -/
  autocorrelation : ∀ {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
      (R : ℝ) (_hR : 0 < R),
    HasSum (fun w : lattice B => ∏ i, Geometry.tent R (realEmbedding w.1 i))
      (covolume B * ∫ t, boxPeriodization B R t ^ 2 ∂boxFundamentalMeasure B hB)

end LinftySVP.Literature
