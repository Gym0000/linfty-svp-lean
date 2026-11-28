import LinftySVP.Lattice.Basic
import LinftySVP.Analysis.BoxPeriodization
import LinftySVP.Preprocessing.Geometry
import LinftySVP.Literature.GeometryOfNumbers
import Mathlib

/-! # Boundary counting for a bounded fundamental cell

The geometric input below is a genuine measurable partition of real coordinate
space, with one common cell volume.  It does not assume a counting or variance
estimate.  In particular the cells must be disjoint as sets, so a closed
fundamental parallelepiped does not supply this interface.

The actual half-open fundamental domain realizes the partition, and the public
T01 real basis specializes the result to the original rational lattice.  T03's
continuous variance identity, T21's geometric preprocessing, and T09's L4
consequence are integrated below to give the actual forced sinc-series bound.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LinftySVP.Superlattice.ForcedTerm

/-- A real half-open box of full side length `R`, centered at `a`. -/
def box {n : ℕ} (a : Fin n → ℝ) (R : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ico (a i - R / 2) (a i + R / 2))

@[simp] theorem mem_box {n : ℕ} {a x : Fin n → ℝ} {R : ℝ} :
    x ∈ box a R ↔ ∀ i, a i - R / 2 ≤ x i ∧ x i < a i + R / 2 := by
  simp [box]

theorem volume_box {n : ℕ} (a : Fin n → ℝ) (R : ℝ) :
    volume (box a R) = ENNReal.ofReal (max R 0) ^ n := by
  simp [box, volume_pi_pi, Real.volume_Ico, ENNReal.ofReal_max]

theorem volume_real_box {n : ℕ} (a : Fin n → ℝ) (R : ℝ) :
    volume.real (box a R) = max R 0 ^ n := by
  rw [Measure.real, volume_box, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (le_max_right _ _)]

theorem volume_box_ne_top {n : ℕ} (a : Fin n → ℝ) (R : ℝ) :
    volume (box a R) ≠ ⊤ := by
  rw [volume_box]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- Geometric cell data.  This is not a new definition of a lattice: the index
type may be the existing lattice subtype.  Full coverage and exact disjointness
retain all boundary points of the half-open fundamental cell. -/
structure CellTiling (n : ℕ) (ι : Type*) (F d : ℝ) where
  center : ι → (Fin n → ℝ)
  cell : ι → Set (Fin n → ℝ)
  covers : ∀ x, ∃ i, x ∈ cell i
  disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j))
  measurable : ∀ i, MeasurableSet (cell i)
  volume_cell : ∀ i, volume (cell i) = ENNReal.ofReal d
  radius : ∀ i x, x ∈ cell i → ∀ k, |x k - center i k| ≤ F

theorem CellTiling.inner_subset_union {n : ℕ} {ι : Type*} {F d R : ℝ}
    (T : CellTiling n ι F d) (a : Fin n → ℝ) (s : Finset ι)
    (hs : ∀ i, i ∈ s ↔ T.center i ∈ box a R) :
    box a (R - 2 * F) ⊆ ⋃ i ∈ s, T.cell i := by
  intro x hx
  obtain ⟨i, hi⟩ := T.covers x
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨(hs i).mpr ?_, hi⟩⟩
  apply mem_box.mpr
  intro k
  have h := (mem_box.mp hx) k
  have hb := abs_le.mp (T.radius i x hi k)
  constructor <;> linarith

theorem CellTiling.union_subset_outer {n : ℕ} {ι : Type*} {F d R : ℝ}
    (T : CellTiling n ι F d) (a : Fin n → ℝ) (s : Finset ι)
    (hs : ∀ i, i ∈ s ↔ T.center i ∈ box a R) :
    (⋃ i ∈ s, T.cell i) ⊆ box a (R + 2 * F) := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
  apply mem_box.mpr
  intro k
  have hc := mem_box.mp ((hs i).mp his) k
  have hb := abs_le.mp (T.radius i x hxi k)
  constructor <;> linarith

theorem CellTiling.volume_real_union {n : ℕ} {ι : Type*} {F d : ℝ}
    (T : CellTiling n ι F d) (hd : 0 ≤ d) (s : Finset ι) :
    volume.real (⋃ i ∈ s, T.cell i) = d * (s.card : ℝ) := by
  have hu := measureReal_biUnion_finset (μ := volume) (s := s) (f := T.cell)
    (fun i _ j _ hij => T.disjoint hij) (fun i _ => T.measurable i)
    (fun i _ => (T.volume_cell i).trans_ne ENNReal.ofReal_ne_top)
  rw [hu]
  simp [Measure.real, T.volume_cell, ENNReal.toReal_ofReal hd, mul_comm]

/-- Boundary counting from the full tiling, for every translated box.  `s`
enumerates precisely the centers in the box, with no grid alignment assumption. -/
theorem CellTiling.count_bounds {n : ℕ} {ι : Type*} {F d R : ℝ}
    (T : CellTiling n ι F d) (hd : 0 ≤ d) (hF : 0 ≤ F) (hR : 0 ≤ R)
    (a : Fin n → ℝ) (s : Finset ι)
    (hs : ∀ i, i ∈ s ↔ T.center i ∈ box a R) :
    max (R - 2 * F) 0 ^ n ≤ d * (s.card : ℝ) ∧
      d * (s.card : ℝ) ≤ (R + 2 * F) ^ n := by
  have hu := T.union_subset_outer a s hs
  have hfin : volume (⋃ i ∈ s, T.cell i) ≠ ⊤ :=
    (measure_mono hu).trans_lt (lt_top_iff_ne_top.mpr (volume_box_ne_top _ _)) |>.ne
  constructor
  · calc
      max (R - 2 * F) 0 ^ n = volume.real (box a (R - 2 * F)) :=
        (volume_real_box _ _).symm
      _ ≤ volume.real (⋃ i ∈ s, T.cell i) :=
        measureReal_mono (T.inner_subset_union a s hs) hfin
      _ = _ := T.volume_real_union hd s
  · calc
      d * (s.card : ℝ) = volume.real (⋃ i ∈ s, T.cell i) :=
        (T.volume_real_union hd s).symm
      _ ≤ volume.real (box a (R + 2 * F)) :=
        measureReal_mono hu (volume_box_ne_top _ _)
      _ = (R + 2 * F) ^ n := by
        rw [volume_real_box, max_eq_left (by linarith)]

/-- The tiling interface is realized by the actual half-open fundamental domain
of a real basis.  Its radius is certified by the sum of the column sup norms.
In particular, this is usable with the published `realVectorBasis B hB`. -/
def basisCellTiling {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (F : ℝ) (hF : (∑ i, ‖b i‖) ≤ F) :
    CellTiling n (Submodule.span ℤ (Set.range b)) F |(Matrix.of b).det| where
  center i := i
  cell i := {x | x - (i : Fin n → ℝ) ∈ ZSpan.fundamentalDomain b}
  covers x := ⟨ZSpan.floor b x, ZSpan.fract_mem_fundamentalDomain b x⟩
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hi' : (-i) +ᵥ x ∈ ZSpan.fundamentalDomain b := by
      change -(i : Fin n → ℝ) + x ∈ ZSpan.fundamentalDomain b
      change x - (i : Fin n → ℝ) ∈ ZSpan.fundamentalDomain b at hi
      simpa only [sub_eq_add_neg, add_comm] using hi
    have hj' : (-j) +ᵥ x ∈ ZSpan.fundamentalDomain b := by
      change -(j : Fin n → ℝ) + x ∈ ZSpan.fundamentalDomain b
      change x - (j : Fin n → ℝ) ∈ ZSpan.fundamentalDomain b at hj
      simpa only [sub_eq_add_neg, add_comm] using hj
    exact hij (neg_injective (((ZSpan.vadd_mem_fundamentalDomain b (-i) x).mp hi').trans
      ((ZSpan.vadd_mem_fundamentalDomain b (-j) x).mp hj').symm))
  measurable i := (ZSpan.fundamentalDomain_measurableSet b).preimage
    (measurable_id.sub measurable_const)
  volume_cell i := by
    change volume ((fun x : Fin n → ℝ => x + -(i : Fin n → ℝ)) ⁻¹'
      ZSpan.fundamentalDomain b) = _
    rw [measure_preimage_add_right, ZSpan.volume_fundamentalDomain]
  radius i x hx k := by
    have hh : ZSpan.fract b (x - (i : Fin n → ℝ)) = x - (i : Fin n → ℝ) :=
      ZSpan.fract_eq_self.mpr hx
    have hn : ‖x - (i : Fin n → ℝ)‖ ≤ ∑ j, ‖b j‖ := by
      rw [← hh]
      exact ZSpan.norm_fract_le b _
    have hk := norm_le_pi_norm (x - (i : Fin n → ℝ)) k
    have hk' : |x k - (i : Fin n → ℝ) k| ≤ ‖x - (i : Fin n → ℝ)‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hk
    exact hk'.trans (hn.trans hF)

/-- Actual-basis specialization, with no abstract tiling premise. -/
theorem basis_count_bounds {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    {F R : ℝ} (hF : (∑ i, ‖b i‖) ≤ F) (hR : 0 ≤ R)
    (a : Fin n → ℝ) (s : Finset (Submodule.span ℤ (Set.range b)))
    (hs : ∀ i, i ∈ s ↔ (i : Fin n → ℝ) ∈ box a R) :
    max (R - 2 * F) 0 ^ n ≤ |(Matrix.of b).det| * (s.card : ℝ) ∧
      |(Matrix.of b).det| * (s.card : ℝ) ≤ (R + 2 * F) ^ n := by
  have hF0 : 0 ≤ F := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hF
  exact (basisCellTiling b F hF).count_bounds (abs_nonneg _) hF0 hR a s hs

theorem finite_basis_box_centers {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (a : Fin n → ℝ) (R : ℝ) :
    {i : Submodule.span ℤ (Set.range b) | (i : Fin n → ℝ) ∈ box a R}.Finite := by
  have hb : Bornology.IsBounded (box a R) :=
    Bornology.IsBounded.pi (fun i => Metric.isBounded_Ico _ _)
  apply Set.Finite.of_finite_image (f := fun i : Submodule.span ℤ (Set.range b) =>
    (i : Fin n → ℝ))
  · apply (ZSpan.setFinite_inter b hb).subset
    rintro x ⟨i, hi, rfl⟩
    exact ⟨hi, i.property⟩
  · intro i _ j _ hij
    exact Subtype.ext hij

/-- Canonical finite enumeration of actual lattice points in the box.
This is mathematical enumeration and carries no algorithmic cost claim. -/
def basisBoxCenters {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (a : Fin n → ℝ) (R : ℝ) : Finset (Submodule.span ℤ (Set.range b)) :=
  (finite_basis_box_centers b a R).toFinset

@[simp] theorem mem_basisBoxCenters {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (a : Fin n → ℝ) (R : ℝ)
    (i : Submodule.span ℤ (Set.range b)) :
    i ∈ basisBoxCenters b a R ↔ (i : Fin n → ℝ) ∈ box a R := by
  simp [basisBoxCenters]

/-- Boundary counting for the original rational input, using T01's real basis
and its existing covolume.  Neither finiteness nor a tiling is assumed. -/
theorem rational_count_bounds {n : ℕ} (B : LinftySVP.RationalBasis n)
    (hB : B.det ≠ 0) {F R : ℝ}
    (hF : (∑ i, ‖LinftySVP.realVectorBasis B hB i‖) ≤ F) (hR : 0 ≤ R)
    (a : Fin n → ℝ) :
    max (R - 2 * F) 0 ^ n ≤ LinftySVP.covolume B *
        ((basisBoxCenters (LinftySVP.realVectorBasis B hB) a R).card : ℝ) ∧
      LinftySVP.covolume B *
        ((basisBoxCenters (LinftySVP.realVectorBasis B hB) a R).card : ℝ) ≤
          (R + 2 * F) ^ n := by
  have hd : |(Matrix.of (LinftySVP.realVectorBasis B hB)).det| =
      LinftySVP.covolume B := by
    have hm : Matrix.of (LinftySVP.realVectorBasis B hB) = (LinftySVP.realBasis B).transpose := by
      ext i j
      exact LinftySVP.realVectorBasis_apply B hB i j
    rw [hm, Matrix.det_transpose, LinftySVP.det_realBasis]
    rfl
  simpa only [hd] using basis_count_bounds (LinftySVP.realVectorBasis B hB) hF hR a
    (basisBoxCenters (LinftySVP.realVectorBasis B hB) a R)
    (mem_basisBoxCenters (LinftySVP.realVectorBasis B hB) a R)

/-- The rational lattice subtype and the span of T01's actual real basis are
equivalent by the public coordinate embedding. -/
def rationalBasisSpanEquiv {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0) :
    lattice B ≃ Submodule.span ℤ (Set.range (realVectorBasis B hB)) :=
  (Analysis.latticeRealEquiv B).trans (Set.equivOfEq
    (congrArg (fun L : Submodule ℤ (Fin n → ℝ) => (L : Set (Fin n → ℝ)))
      (realLattice_eq_span_basis B hB)))

theorem boxPeriodization_eq_basisBoxCenters (L6 : Literature.BoxPeriodization)
    {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) (hR : 0 < R)
    (t : Fin n → ℝ) :
    Analysis.boxPeriodization B R t =
      ((basisBoxCenters (realVectorBasis B hB) (-t) R).card : ℝ) := by
  rw [Analysis.boxPeriodization_eq_ncard L6 B hB R hR]
  have he := (rationalBasisSpanEquiv B hB).subtypeEquiv
    (p := fun w : lattice B => t + realEmbedding w.1 ∈ Analysis.realMidpointBox R)
    (q := fun w : Submodule.span ℤ (Set.range (realVectorBasis B hB)) =>
      (w : Fin n → ℝ) ∈ box (-t) R) (by
      intro w
      change (∀ i, -(R / 2) ≤ t i + realEmbedding w.1 i ∧
        t i + realEmbedding w.1 i < R / 2) ↔ _
      rw [mem_box]
      change _ ↔ ∀ i, -t i - R / 2 ≤ realEmbedding w.1 i ∧
        realEmbedding w.1 i < -t i + R / 2
      constructor <;> intro hw i <;> constructor <;> linarith [(hw i).1, (hw i).2])
  have hc := Set.ncard_congr'
    (S := {w : lattice B | t + realEmbedding w.1 ∈ Analysis.realMidpointBox R})
    (T := {w : Submodule.span ℤ (Set.range (realVectorBasis B hB)) |
      (w : Fin n → ℝ) ∈ box (-t) R}) he
  rw [hc, Set.ncard_eq_toFinset_card _ (finite_basis_box_centers _ _ _)]
  rfl

/-- Boundary counting for T03's actual continuous periodisation. -/
theorem boxPeriodization_count_bounds (L6 : Literature.BoxPeriodization)
    {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0) {F R : ℝ}
    (hF : (∑ i, ‖realVectorBasis B hB i‖) ≤ F) (hR : 0 < R)
    (t : Fin n → ℝ) :
    max (R - 2 * F) 0 ^ n ≤ covolume B * Analysis.boxPeriodization B R t ∧
      covolume B * Analysis.boxPeriodization B R t ≤ (R + 2 * F) ^ n := by
  rw [boxPeriodization_eq_basisBoxCenters L6 B hB R hR]
  exact rational_count_bounds B hB hF hR.le (-t)

private theorem exp_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx (show 1 - x + x = 1 by ring)
  have he : Real.exp 1 ≤ 3 := by
    linarith [Real.exp_one_lt_d9]
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hc
  nlinarith [mul_nonneg hx (sub_nonneg.mpr he)]

/-- The upper binomial estimate used in the relative boundary error. -/
theorem one_add_pow_le {n : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hnx : (n : ℝ) * x ≤ 1) :
    (1 + x) ^ n ≤ 1 + 2 * n * x := by
  have hbase : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    (1 + x) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by linarith) hbase n
    _ = Real.exp ((n : ℝ) * x) := (Real.exp_nat_mul x n).symm
    _ ≤ 1 + 2 * ((n : ℝ) * x) :=
      exp_le_one_add_two_mul (mul_nonneg (Nat.cast_nonneg _) hx) hnx
    _ = _ := by ring

/-- A count sandwiched by the two boundary volumes has relative error at most
`4 n F/R`.  Positive dimension is needed only to infer `2F ≤ R` here. -/
theorem relative_error_of_count_bounds {n : ℕ} {F R V : ℝ}
    (hn : 1 ≤ n) (hF : 0 ≤ F) (hR : 0 < R)
    (hsmall : 2 * n * F / R ≤ 1)
    (hb : max (R - 2 * F) 0 ^ n ≤ V ∧ V ≤ (R + 2 * F) ^ n) :
    |V / R ^ n - 1| ≤ 4 * n * F / R := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnx : (n : ℝ) * (2 * F / R) ≤ 1 := by
    convert hsmall using 1; ring
  have hx : 0 ≤ 2 * F / R := div_nonneg (by positivity) hR.le
  have hx1 : 2 * F / R ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hx]
  have hFR : 0 ≤ R - 2 * F := by
    have := (div_le_one hR).mp hx1
    linarith
  have hlo : 1 - (n : ℝ) * (2 * F / R) ≤ (1 - 2 * F / R) ^ n := by
    have hh := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(2 * F / R)) n
    convert hh using 1; ring
  have hup := one_add_pow_le hx hnx
  have hpow : 0 < R ^ n := pow_pos hR n
  have hminus : (R - 2 * F) ^ n / R ^ n = (1 - 2 * F / R) ^ n := by
    rw [← div_pow]
    congr 1
    field_simp
  have hplus : (R + 2 * F) ^ n / R ^ n = (1 + 2 * F / R) ^ n := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [max_eq_left hFR] at hb
  have hle := (div_le_div_of_nonneg_right hb.1 hpow.le)
  have hge := (div_le_div_of_nonneg_right hb.2 hpow.le)
  rw [hminus] at hle
  rw [hplus] at hge
  have heq : 4 * (n : ℝ) * F / R = 2 * ((n : ℝ) * (2 * F / R)) := by ring
  rw [heq]
  apply abs_le.mpr
  constructor <;> nlinarith

/-- The forced variance estimate for the published sinc series itself.  The
only analysis input is L6; pointwise counting is proved from the actual cell
tiling above and is integrated over T03's continuous fundamental-domain law. -/
theorem theta_le_boundary (L6 : Literature.BoxPeriodization)
    {n : ℕ} (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    {F R : ℝ} (hF : (∑ i, ‖realVectorBasis B hB i‖) ≤ F)
    (hR : 0 < R) (hsmall : 2 * n * F / R ≤ 1) :
    Analysis.theta B R ≤ 16 * (n : ℝ) ^ 2 * (F / R) ^ 2 := by
  have hF0 : 0 ≤ F := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hF
  rw [← Analysis.boxPeriodization_variance L6 B hB R hR]
  unfold Analysis.boxVariance Analysis.boxMean
  rw [← integral_div]
  have hi : (∫ t, (Analysis.boxPeriodization B R t - R ^ n / covolume B) ^ 2 /
      (R ^ n / covolume B) ^ 2 ∂Analysis.boxFundamentalMeasure B hB) ≤
      (4 * (n : ℝ) * F / R) ^ 2 := by
    calc
      _ ≤ ∫ _ : Fin n → ℝ, (4 * (n : ℝ) * F / R) ^ 2
          ∂Analysis.boxFundamentalMeasure B hB := by
        apply integral_mono_of_nonneg
          (Filter.Eventually.of_forall (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)))
          (integrable_const _)
        apply Filter.Eventually.of_forall
        intro t
        have herr := relative_error_of_count_bounds hn hF0 hR hsmall
          (boxPeriodization_count_bounds L6 B hB hF hR t)
        have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr herr
        rw [sq_abs] at hs
        have he : (Analysis.boxPeriodization B R t - R ^ n / covolume B) ^ 2 /
            (R ^ n / covolume B) ^ 2 =
            (covolume B * Analysis.boxPeriodization B R t / R ^ n - 1) ^ 2 := by
          field_simp [(covolume_pos hB).ne', hR.ne']
        exact he.trans_le hs
      _ = _ := by simp
  convert hi using 1; ring

theorem realVectorBasis_norm_sum_eq_columnRadius {n : ℕ} (B : RationalBasis n)
    (hB : B.det ≠ 0) :
    (∑ i, ‖realVectorBasis B hB i‖) = Preprocessing.columnRadius B := by
  apply Finset.sum_congr rfl
  intro i _
  have he : realVectorBasis B hB i = realEmbedding (FasterSVP.GDD26.col B i) := by
    ext j
    exact realVectorBasis_apply B hB i j
  rw [he, norm_realEmbedding]

theorem theta_le_columnRadius (L6 : Literature.BoxPeriodization)
    {n : ℕ} (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) {F R : ℝ}
    (hF : Preprocessing.columnRadius B ≤ F) (hR : 0 < R)
    (hsmall : 2 * n * F / R ≤ 1) :
    Analysis.theta B R ≤ 16 * (n : ℝ) ^ 2 * (F / R) ^ 2 :=
  theta_le_boundary L6 B hn hB (by rwa [realVectorBasis_norm_sum_eq_columnRadius]) hR hsmall

theorem covolume_eq_of_sameLattice {n : ℕ} {A B : RationalBasis n}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (h : FasterSVP.GDD26.SameLattice A B) : covolume A = covolume B := by
  have hr : realLattice A = realLattice B := by
    ext x
    simp only [mem_realLattice_iff]
    rw [show lattice A = lattice B from h]
  rw [← realLattice_covolume A hA, hr, realLattice_covolume B hB]

/-- Θ is a property of the lattice, not the basis chosen for the cell proof. -/
theorem theta_eq_of_sameLattice (L6 : Literature.BoxPeriodization)
    {n : ℕ} {A B : RationalBasis n} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (h : FasterSVP.GDD26.SameLattice A B) {R : ℝ} (hR : 0 < R) :
    Analysis.theta A R = Analysis.theta B R := by
  have hm : Analysis.latticeTentMass A R = Analysis.latticeTentMass B R := by
    unfold Analysis.latticeTentMass
    rw [show lattice A = lattice B from h]
  have ha := Analysis.theta_tent_identity L6 A hA R hR
  have hb := Analysis.theta_tent_identity L6 B hB R hR
  rw [covolume_eq_of_sameLattice hA hB h, hm] at ha
  linarith

/-- A correct lower scale is sufficient for the packing range as soon as
`η ≤ 1/8`.  The dimension threshold must enforce this side condition before
using the T06 `9/8` theorem. -/
theorem correct_scale_width {ℓ lam η R : ℝ} (hℓ : 0 ≤ ℓ)
    (hlam : lam ≤ (1 + η) * ℓ) (hη : η ≤ 1 / 8) (hR : ℓ ≤ R) :
    8 * lam / 9 ≤ R := by
  nlinarith

/-- For the prescribed `η=n⁻³`, the extra packing threshold is just `n≥2`.
This arithmetic lemma accepts `η` as input; it introduces no competing schedule
or definition of T19's parameter. -/
theorem eta_le_eighth {n : ℕ} (hn : 2 ≤ n) {η : ℝ}
    (hη : η ≤ 1 / (n : ℝ) ^ 3) : η ≤ 1 / 8 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn' 3
    norm_num at hh ⊢
    exact hh
  exact hη.trans (one_div_le_one_div_of_le (by norm_num) hc)

theorem columnRadius_smul {n : ℕ} (B : RationalBasis n) (q : ℚ) :
    Preprocessing.columnRadius (q • B) = |(q : ℝ)| * Preprocessing.columnRadius B := by
  unfold Preprocessing.columnRadius
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : FasterSVP.GDD26.col (q • B) i = q • FasterSVP.GDD26.col B i := rfl
  rw [he]
  change ‖q • FasterSVP.GDD26.col B i‖ = _
  rw [norm_smul, ← Rat.norm_cast_real q, Real.norm_eq_abs]
  rfl

theorem det_inv_nat_smul_ne_zero {n p : ℕ} (B : RationalBasis n)
    (hB : B.det ≠ 0) (hp : p ≠ 0) : (((p : ℚ)⁻¹ • B).det) ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hp))) hB

theorem sameLattice_smul {n : ℕ} {A B : RationalBasis n}
    (h : FasterSVP.GDD26.SameLattice A B) (q : ℚ) :
    FasterSVP.GDD26.SameLattice (q • A) (q • B) := by
  have hm (M : RationalBasis n) : lattice (q • M) = (fun v => q • v) '' lattice M := by
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨latticeMap M z, ⟨z, rfl⟩, by simp [latticeMap, Matrix.smul_mulVec]⟩
    · rintro ⟨v, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, by simp [Matrix.smul_mulVec]⟩
  change lattice (q • A) = lattice (q • B)
  rw [hm, hm, show lattice A = lattice B from h]

theorem dualBasis_inv_nat_smul {n p : ℕ} (B : RationalBasis n)
    (hB : B.det ≠ 0) (hp : p ≠ 0) :
    Analysis.dualBasis ((p : ℚ)⁻¹ • B) = (p : ℚ) • Analysis.dualBasis B := by
  let : Invertible ((p : ℚ)⁻¹) := invertibleOfNonzero (inv_ne_zero (by exact_mod_cast hp))
  unfold Analysis.dualBasis
  rw [Matrix.inv_smul B ((p : ℚ)⁻¹) (isUnit_iff_ne_zero.mpr hB), Matrix.transpose_smul,
    invOf_eq_inv, inv_inv]

theorem theta_coordinate_tsum {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0) (R : ℝ) :
    Analysis.theta B R = ∑' z : Fin n → ℤ,
      if z = 0 then 0 else Analysis.sincWeight R (Analysis.dualCoordinate B z) := by
  let e : (Fin n → ℤ) ≃ lattice (Analysis.dualBasis B) := Equiv.ofBijective
    (fun z => ⟨latticeMap (Analysis.dualBasis B) z, ⟨z, rfl⟩⟩) (by
      constructor
      · intro z w he
        have he' := Matrix.mulVec_injective_of_det_ne_zero (Analysis.dualBasis_det_ne_zero hB)
          (congrArg Subtype.val he)
        ext i
        exact_mod_cast congrFun he' i
      · rintro ⟨v, z, rfl⟩
        exact ⟨z, rfl⟩)
  unfold Analysis.theta
  rw [← e.tsum_eq]
  apply tsum_congr
  intro z
  have hz : latticeMap (Analysis.dualBasis B) z = 0 ↔ z = 0 := by
    constructor
    · intro he
      have hh := Matrix.mulVec_injective_of_det_ne_zero (Analysis.dualBasis_det_ne_zero hB)
        (show (Analysis.dualBasis B).mulVec (fun i => (z i : ℚ)) =
          (Analysis.dualBasis B).mulVec 0 by simpa [latticeMap] using he)
      ext i
      have hi : (z i : ℚ) = 0 := congrFun hh i
      exact_mod_cast hi
    · rintro rfl
      exact map_zero _
  change (if latticeMap (Analysis.dualBasis B) z = 0 then 0 else
    Analysis.sincWeight R (realEmbedding (latticeMap (Analysis.dualBasis B) z))) = _
  by_cases h : z = 0
  · simp only [ite_eq_left h, ite_eq_left (hz.mpr h)]
  · simp only [ite_eq_right h, ite_eq_right (fun hh => h (hz.mp hh))]
    rfl

/-- The forced series can be presented as Θ of `L/p` at width `R`, or Θ of
`L` at width `pR`.  This is a direct equality of the actual sinc series. -/
theorem theta_fine_eq_prime_width {n p : ℕ} (B : RationalBasis n)
    (hB : B.det ≠ 0) (hp : p ≠ 0) (R : ℝ) :
    Analysis.theta ((p : ℚ)⁻¹ • B) R = Analysis.theta B ((p : ℝ) * R) := by
  rw [theta_coordinate_tsum _ (det_inv_nat_smul_ne_zero B hB hp), theta_coordinate_tsum B hB]
  apply tsum_congr
  intro z
  split_ifs
  · rfl
  · unfold Analysis.dualCoordinate
    rw [dualBasis_inv_nat_smul B hB hp]
    have hcoord : realEmbedding (latticeMap ((p : ℚ) • Analysis.dualBasis B) z) =
        (p : ℝ) • realEmbedding (latticeMap (Analysis.dualBasis B) z) := by
      ext i
      simp [latticeMap, realEmbedding, Matrix.smul_mulVec]
    rw [hcoord]
    unfold Analysis.sincWeight
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem covolume_div_prime_le {n p h : ℕ} (B : RationalBasis n) {ell : ℝ}
    (hell : 0 < ell) (hp : 0 < p)
    (hprime : (9 / 8 : ℝ) ^ n * covolume B / ell ^ n * (2 : ℝ) ^ (4 * h) ≤ p) :
    covolume B / (p : ℝ) ≤ ell ^ n * (8 / 9 : ℝ) ^ n / (2 : ℝ) ^ (4 * h) := by
  apply (div_le_iff₀ (by exact_mod_cast hp)).mpr
  have hm := mul_le_mul_of_nonneg_left hprime
    (show 0 ≤ ell ^ n * (8 / 9 : ℝ) ^ n / (2 : ℝ) ^ (4 * h) by positivity)
  have he : ell ^ n * (8 / 9 : ℝ) ^ n / (2 : ℝ) ^ (4 * h) *
      ((9 / 8 : ℝ) ^ n * covolume B / ell ^ n * (2 : ℝ) ^ (4 * h)) = covolume B := by
    have hz : (8 / 9 : ℝ) ^ n * (9 / 8 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    field_simp [hell.ne']
    rw [hz, one_mul]
  rwa [he] at hm

/-- Equation (F-forced), with an actual preprocessed basis divided by `p`.
The only standard input is L4; the geometric preprocessing exists in T21.
The prime-size lower bound is the construction's numerical premise. -/
theorem preprocessed_fine_radius_bound (L4 : Literature.CubeMinkowski)
    {n p h : ℕ} (B C : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    (hC : Preprocessing.Geometry B C) {ell : ℝ}
    (hell : 0 < ell) (hscale : ell ≤ shortestLength B) (hp : 0 < p)
    (hprime : (9 / 8 : ℝ) ^ n * covolume B / ell ^ n * (2 : ℝ) ^ (4 * h) ≤ p) :
    Preprocessing.columnRadius ((p : ℚ)⁻¹ • C) ≤
      (n : ℝ) ^ 3 * Preprocessing.reductionFactor n * ell *
        (8 / 9 : ℝ) ^ n / (2 : ℝ) ^ (4 * h) := by
  have hlam := shortestLength_pos B hn hB
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : Real.sqrt n ≤ n := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith
  have hmin' : FasterSVP.GDD26.lambdaN B ≤
      (n : ℝ) * covolume B / ell ^ (n - 1) := by
    calc
      _ ≤ Real.sqrt n * covolume B / shortestLength B ^ (n - 1) := L4.lambdaN_le B hn hB
      _ ≤ (n : ℝ) * covolume B / shortestLength B ^ (n - 1) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsqrt (covolume_nonneg B)) (by positivity)
      _ ≤ (n : ℝ) * covolume B / ell ^ (n - 1) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (Nat.cast_nonneg _) (covolume_nonneg B)) (pow_pos hell _)
          (pow_le_pow_left₀ hell.le hscale _)
  have hcell := hC.columnRadius_bound
  have hcell' : Preprocessing.columnRadius C ≤
      (n : ℝ) ^ 3 * Preprocessing.reductionFactor n * covolume B / ell ^ (n - 1) := by
    calc
      _ ≤ (n : ℝ) ^ 2 * Preprocessing.reductionFactor n * FasterSVP.GDD26.lambdaN B := hcell
      _ ≤ (n : ℝ) ^ 2 * Preprocessing.reductionFactor n *
          ((n : ℝ) * covolume B / ell ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left hmin' (by unfold Preprocessing.reductionFactor; positivity)
      _ = _ := by ring
  rw [columnRadius_smul]
  have hinv : |(((p : ℚ)⁻¹ : ℚ) : ℝ)| = 1 / (p : ℝ) := by
    rw [Rat.cast_inv, Rat.cast_natCast, abs_inv, abs_of_pos (by exact_mod_cast hp), one_div]
  rw [hinv]
  have hvol := covolume_div_prime_le B hell hp hprime
  calc
    _ ≤ (1 / (p : ℝ)) * ((n : ℝ) ^ 3 * Preprocessing.reductionFactor n *
        covolume B / ell ^ (n - 1)) := mul_le_mul_of_nonneg_left hcell' (by positivity)
    _ = ((n : ℝ) ^ 3 * Preprocessing.reductionFactor n / ell ^ (n - 1)) *
        (covolume B / (p : ℝ)) := by ring
    _ ≤ ((n : ℝ) ^ 3 * Preprocessing.reductionFactor n / ell ^ (n - 1)) *
        (ell ^ n * (8 / 9 : ℝ) ^ n / (2 : ℝ) ^ (4 * h)) :=
      mul_le_mul_of_nonneg_left hvol (by unfold Preprocessing.reductionFactor; positivity)
    _ = _ := by
      have he : ell ^ n = ell ^ (n - 1) * ell := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        rw [pow_succ]
      rw [he]
      field_simp

end LinftySVP.Superlattice.ForcedTerm
