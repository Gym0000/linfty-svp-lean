import LinftySVP.Geometry.BoxMoments
import LinftySVP.Superlattice.GoodEvent
import LinftySVP.Algorithm.Scales

/-!
# Compatible midpoints for a shortest difference

The finite sets below use the *left endpoint* `x` to name the midpoint
`x - v/2`.  Thus no assumption that `v/2` belongs to the grid is made.  The
binary condition means that in each coordinate one of `x` and `x-v` belongs
to the inner interval.  All interval endpoints remain lower closed and upper
open.  This is a statement about the ideal finite shift law, not a machine
implementation of the terminal search.
-/

noncomputable section

open scoped BigOperators Classical

namespace LinftySVP.Geometry

variable {n : ℕ}

/-- The two terminal binary classes in one coordinate are compatible. -/
def targetCoordinate (ell x y : ℚ) : Prop :=
  x ∈ Set.Ico (-(ell / 2)) (ell / 2) ∨ y ∈ Set.Ico (-(ell / 2)) (ell / 2)

/-- Each coordinate has at least one endpoint in the inner interval. -/
def targetCompatible (ell : ℚ) (x y : Fin n → ℚ) : Prop :=
  ∀ i, targetCoordinate ell (x i) (y i)

/-- All left endpoints whose midpoint for difference `v` belongs to `B_ell`. -/
def targetFullPoints (δ ell : ℚ) (v : Fin n → ℚ) : Finset (Grid.grid n δ) :=
  gridBoxPoints δ (fun i => v i / 2 - ell / 2) ell

/-- The surviving midpoint locations after the terminal binary test. -/
def targetPoints (δ ell : ℚ) (v : Fin n → ℚ) : Finset (Grid.grid n δ) :=
  (targetFullPoints δ ell v).filter
    (fun x => targetCompatible ell x.val (x.val - v))

/-- Midpoint locations deleted by the binary test. -/
def targetDeletedPoints (δ ell : ℚ) (v : Fin n → ℚ) : Finset (Grid.grid n δ) :=
  (targetFullPoints δ ell v).filter
    (fun x => ¬ targetCompatible ell x.val (x.val - v))

def targetCount (B : RationalBasis n) (δ ell : ℚ) (v : Fin n → ℚ)
    (a : Grid.GridQuotient B δ) : ℕ :=
  fiberCount (targetPoints δ ell v) (Grid.classOf B δ) a

def targetDeletedCount (B : RationalBasis n) (δ ell : ℚ) (v : Fin n → ℚ)
    (a : Grid.GridQuotient B δ) : ℕ :=
  fiberCount (targetDeletedPoints δ ell v) (Grid.classOf B δ) a

theorem mem_targetFullPoints {δ ell : ℚ} (hδ : 0 < δ)
    (v : Fin n → ℚ) (x : Grid.grid n δ) :
    x ∈ targetFullPoints δ ell v ↔
      (fun i => x.val i - v i / 2) ∈ midpointCube ell := by
  rw [targetFullPoints, mem_gridBoxPoints hδ]
  constructor <;> intro hx i <;> have hi := hx i
  · constructor <;> linarith [hi.1, hi.2]
  · constructor <;> linarith [hi.1, hi.2]

theorem mem_targetPoints {δ ell : ℚ} (hδ : 0 < δ)
    (v : Fin n → ℚ) (x : Grid.grid n δ) :
    x ∈ targetPoints δ ell v ↔
      (fun i => x.val i - v i / 2) ∈ midpointCube ell ∧
        targetCompatible ell x.val (x.val - v) := by
  simp only [targetPoints, Finset.mem_filter, mem_targetFullPoints hδ]

theorem targetCount_add_deleted (B : RationalBasis n) (δ ell : ℚ)
    (v : Fin n → ℚ) (a : Grid.GridQuotient B δ) :
    targetCount B δ ell v a + targetDeletedCount B δ ell v a =
      boxCount B δ v ell a := by
  unfold targetCount targetDeletedCount fiberCount targetPoints targetDeletedPoints
  rw [Finset.filter_filter, Finset.filter_filter]
  have h := Finset.card_filter_add_card_filter_not
    (s := (targetFullPoints δ ell v).filter (fun x => Grid.classOf B δ x = a))
    (p := fun x => targetCompatible ell x.val (x.val - v))
  simpa only [Finset.filter_filter, and_comm, boxCount, fiberCount, targetFullPoints] using h

/-- The central interval deleted in one coordinate, expressed at the left
endpoint rather than at a potentially half-grid midpoint. -/
def targetDeletionLower (ell v : ℚ) : ℚ :=
  if 0 ≤ v then ell / 2 else v + ell / 2

def targetDeletionWidth (ell v : ℚ) : ℚ := max (|v| - ell) 0

theorem targetDeletionWidth_nonneg (ell v : ℚ) :
    0 ≤ targetDeletionWidth ell v := le_max_right _ _

theorem targetDeletionWidth_le {ell v η : ℚ} (hell : 0 ≤ ell) (hη : 0 ≤ η)
    (hv : |v| ≤ (1 + η) * ell) : targetDeletionWidth ell v ≤ η * ell := by
  unfold targetDeletionWidth
  exact max_le (by nlinarith) (mul_nonneg hη hell)

/-- A deleted coordinate lies in the central interval. In particular, when
`|v| ≤ ell` this interval is empty and no coordinate can be deleted. -/
theorem targetCoordinate_deleted_interval {ell v x : ℚ} (hell : 0 < ell)
    (hx : x - v / 2 ∈ Set.Ico (-(ell / 2)) (ell / 2))
    (hbad : ¬ targetCoordinate ell x (x - v)) :
    x ∈ Set.Ico (targetDeletionLower ell v)
      (targetDeletionLower ell v + targetDeletionWidth ell v) := by
  simp only [targetCoordinate, not_or, Set.mem_Ico, not_and_or, not_le, not_lt] at hbad
  rcases hbad with ⟨hxout, hyout⟩
  rcases le_total 0 v with hv | hv
  · have hxlo : ell / 2 ≤ x := by rcases hxout with h | h <;> linarith [hx.1]
    have hyhi : x - v < -(ell / 2) := by rcases hyout with h | h <;> linarith [hx.2]
    have hwidth : 0 < v - ell := by linarith
    simp only [targetDeletionLower, ite_eq_left hv, targetDeletionWidth,
      abs_of_nonneg hv, max_eq_left hwidth.le, Set.mem_Ico]
    constructor <;> linarith
  · have hxhi : x < -(ell / 2) := by rcases hxout with h | h <;> linarith [hx.2]
    have hylo : ell / 2 ≤ x - v := by rcases hyout with h | h <;> linarith [hx.1]
    have hvlt : v < 0 := by linarith
    have hwidth : 0 < -v - ell := by linarith
    simp only [targetDeletionLower, ite_eq_right (not_le.mpr hvlt), targetDeletionWidth,
      abs_of_nonpos hv, max_eq_left hwidth.le, Set.mem_Ico]
    constructor <;> linarith

/-- Grid alignment of the central deletion width follows from alignment of
the scale and the target, rather than from any midpoint-grid assumption. -/
theorem targetDeletionWidth_aligned {δ ell v : ℚ} (hδ : 0 < δ)
    (hellgrid : ell ∈ Grid.grid1 δ) (hvgrid : v ∈ Grid.grid1 δ) :
    ∃ m : ℕ, targetDeletionWidth ell v = m * δ := by
  have habs : |v| ∈ Grid.grid1 δ := by
    rcases le_total 0 v with hv | hv
    · simpa only [abs_of_nonneg hv] using hvgrid
    · simpa only [abs_of_nonpos hv] using (Grid.grid1 δ).neg_mem hvgrid
  have hw : targetDeletionWidth ell v ∈ Grid.grid1 δ := by
    unfold targetDeletionWidth
    rcases le_total 0 (|v| - ell) with h | h
    · rw [max_eq_left h]
      exact (Grid.grid1 δ).sub_mem habs hellgrid
    · rw [max_eq_right h]
      exact (Grid.grid1 δ).zero_mem
  obtain ⟨k, hk⟩ := hw
  have hk0 : 0 ≤ k := by
    have : (0 : ℚ) ≤ k := by
      have := targetDeletionWidth_nonneg ell v
      rw [← hk] at this
      exact nonneg_of_mul_nonneg_right this hδ
    exact_mod_cast this
  refine ⟨k.toNat, ?_⟩
  have he : (k.toNat : ℚ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
  rw [he, mul_comm]
  exact hk.symm

/-- A rectangular container for deletions at coordinate `i`. -/
def targetDeletionBox (δ ell : ℚ) (v : Fin n → ℚ) (i : Fin n) :
    Finset (Fin n → ℚ) :=
  Grid.boxPoints δ 0
    (fun j => if j = i then targetDeletionLower ell (v i) else v j / 2 - ell / 2)
    (fun j => (if j = i then targetDeletionLower ell (v i) else v j / 2 - ell / 2) +
      if j = i then targetDeletionWidth ell (v i) else ell)

theorem targetDeletion_coordinate_subset {δ ell : ℚ} (hδ : 0 < δ) (hell : 0 < ell)
    (v : Fin n → ℚ) (i : Fin n) :
    ((targetFullPoints δ ell v).filter
      (fun x => ¬ targetCoordinate ell (x.val i) ((x.val - v) i))).image
        (fun x => x.val) ⊆ targetDeletionBox δ ell v i := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
  subst x
  obtain ⟨hy, hbad⟩ := Finset.mem_filter.mp hy
  have hm := (mem_targetFullPoints hδ v y).mp hy
  rw [targetDeletionBox, Grid.mem_boxPoints hδ]
  refine ⟨by simp only [Grid.mem_translatedGrid, sub_zero]; exact y.property, ?_⟩
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [ite_true] using targetCoordinate_deleted_interval hell (hm i) hbad
  · simp only [hji, ite_false, Set.mem_Ico]
    have hj := hm j
    constructor <;> linarith [hj.1, hj.2]

theorem targetDeletionBox_card_le {δ ell η : ℚ} (hδ : 0 < δ) (hell : 0 < ell)
    (hη : 0 ≤ η) (hellgrid : ell ∈ Grid.grid1 δ) (v : Fin n → ℚ)
    (hvgrid : v ∈ Grid.grid n δ) (hv : ∀ i, |v i| ≤ (1 + η) * ell) (i : Fin n) :
    ((targetDeletionBox δ ell v i).card : ℝ) ≤
      (η : ℝ) * (ell : ℝ) ^ n / (δ : ℝ) ^ n := by
  obtain ⟨m, hm⟩ := targetDeletionWidth_aligned hδ hellgrid (hvgrid i)
  obtain ⟨l, hl⟩ := targetDeletionWidth_aligned hδ ((Grid.grid1 δ).zero_mem)
    hellgrid
  have hl' : ell = l * δ := by
    simpa only [targetDeletionWidth, abs_of_pos hell, sub_zero,
      max_eq_left hell.le] using hl
  let widths : Fin n → ℚ := fun j => if j = i then targetDeletionWidth ell (v i) else ell
  let lengths : Fin n → ℕ := fun j => if j = i then m else l
  have ha (j : Fin n) : widths j = lengths j * δ := by
    dsimp [widths, lengths]
    split_ifs <;> assumption
  have hc := Grid.card_boxPoints_real hδ (0 : Fin n → ℚ)
    (fun j => if j = i then targetDeletionLower ell (v i) else v j / 2 - ell / 2)
    widths lengths ha
  change ((targetDeletionBox δ ell v i).card : ℝ) =
    (∏ j, (widths j : ℝ)) / (δ : ℝ) ^ n at hc
  rw [hc]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by exact_mod_cast hδ.le) _)
  have hp : (∏ j, (widths j : ℝ)) ≤
      ∏ j : Fin n, ((if j = i then (η : ℝ) else 1) * (ell : ℝ)) := by
    apply Finset.prod_le_prod₀
    · intro j _
      dsimp [widths]
      split_ifs
      · exact_mod_cast targetDeletionWidth_nonneg ell (v i)
      · exact_mod_cast hell.le
    · intro j _
      dsimp [widths]
      by_cases hji : j = i
      · simp only [hji, ite_true]
        exact_mod_cast targetDeletionWidth_le hell.le hη (hv i)
      · simp only [hji, ite_false, one_mul]
        exact le_rfl
  simpa only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp

/-- The union bound is on midpoint locations; duplicate list values play no
role in this geometric count. -/
theorem targetDeletedPoints_card_le {δ ell η : ℚ} (hδ : 0 < δ) (hell : 0 < ell)
    (hη : 0 ≤ η) (hellgrid : ell ∈ Grid.grid1 δ) (v : Fin n → ℚ)
    (hvgrid : v ∈ Grid.grid n δ) (hv : ∀ i, |v i| ≤ (1 + η) * ell) :
    ((targetDeletedPoints δ ell v).card : ℝ) ≤
      (n : ℝ) * η * (ell : ℝ) ^ n / (δ : ℝ) ^ n := by
  let coordinate (i : Fin n) := (targetFullPoints δ ell v).filter
    (fun x => ¬ targetCoordinate ell (x.val i) ((x.val - v) i))
  have hcover : targetDeletedPoints δ ell v ⊆ Finset.univ.biUnion coordinate := by
    intro x hx
    obtain ⟨hx, hbad⟩ := Finset.mem_filter.mp hx
    change ¬ ∀ i, targetCoordinate ell (x.val i) ((x.val - v) i) at hbad
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  have hc : (targetDeletedPoints δ ell v).card ≤ ∑ i, (coordinate i).card :=
    (Finset.card_le_card hcover).trans (Finset.card_biUnion_le)
  have hcoord (i : Fin n) : ((coordinate i).card : ℝ) ≤
      (η : ℝ) * (ell : ℝ) ^ n / (δ : ℝ) ^ n := by
    have hi := Finset.card_le_card (targetDeletion_coordinate_subset hδ hell v i)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hi
    have hi' : ((coordinate i).card : ℝ) ≤ (targetDeletionBox δ ell v i).card := by
      exact_mod_cast hi
    exact hi'.trans (targetDeletionBox_card_le hδ hell hη hellgrid v hvgrid hv i)
  calc
    ((targetDeletedPoints δ ell v).card : ℝ) ≤ ∑ i, ((coordinate i).card : ℝ) := by
      exact_mod_cast hc
    _ ≤ ∑ _ : Fin n, (η : ℝ) * (ell : ℝ) ^ n / (δ : ℝ) ^ n :=
      Finset.sum_le_sum (fun i _ => hcoord i)
    _ = _ := by simp; ring

/-- Averaging the actual deleted fibers gives the expected deletion count.
The normalization is the proved cardinality of the actual lattice quotient. -/
theorem finiteAverage_targetDeletedCount_le (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ ell η : ℚ} (hδ : 0 < δ) (hell : 0 < ell) (hη : 0 ≤ η)
    (hgrid : latticeSubgroup B ≤ Grid.grid n δ) (hellgrid : ell ∈ Grid.grid1 δ)
    [Fintype (Grid.GridQuotient B δ)] (v : Fin n → ℚ)
    (hvgrid : v ∈ Grid.grid n δ) (hv : ∀ i, |v i| ≤ (1 + η) * ell) :
    finiteAverage (fun a => (targetDeletedCount B δ ell v a : ℝ)) ≤
      (n : ℝ) * η * ((ell : ℝ) ^ n / covolume B) := by
  change finiteAverage (fun a =>
    (fiberCount (targetDeletedPoints δ ell v) (Grid.classOf B δ) a : ℝ)) ≤ _
  rw [finiteAverage_fiberCount]
  have hcard := Grid.card_gridQuotient B hB δ hδ hgrid
  rw [Nat.card_eq_fintype_card] at hcard
  rw [hcard]
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hD := covolume_pos hB
  calc
    _ ≤ ((n : ℝ) * η * (ell : ℝ) ^ n / (δ : ℝ) ^ n) /
        (covolume B / (δ : ℝ) ^ n) :=
      div_le_div_of_nonneg_right (targetDeletedPoints_card_le hδ hell hη hellgrid v hvgrid hv)
        (div_nonneg hD.le (pow_nonneg hd.le _))
    _ = _ := by field_simp

/-- The numerical Chebyshev--Markov calculation, with its two random
observables explicit.  It derives the probability of a small surviving count
from the variance of the full count and the mean number of deletions. -/
theorem finiteAverage_survivor_failure {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (full deleted : Ω → ℝ) {μ θ b : ℝ} (hμ : 0 < μ)
    (hdeleted : ∀ a, 0 ≤ deleted a)
    (hvar : finiteAverage (fun a => (full a - μ) ^ 2) ≤ θ * μ ^ 2)
    (hmean : finiteAverage deleted ≤ b * μ) :
    finiteAverage (fun a => if full a - deleted a < μ / 4 then (1 : ℝ) else 0) ≤
      4 * θ + 4 * b := by
  have hpoint (a : Ω) :
      (if full a - deleted a < μ / 4 then (1 : ℝ) else 0) ≤
        (full a - μ) ^ 2 * (4 / μ ^ 2) + deleted a * (4 / μ) := by
    by_cases hbad : full a - deleted a < μ / 4
    · rw [ite_eq_left hbad]
      by_cases hlow : full a < μ / 2
      · have hsq : μ ^ 2 / 4 ≤ (full a - μ) ^ 2 := by nlinarith [sq_nonneg (full a)]
        have hfirst : 1 ≤ (full a - μ) ^ 2 * (4 / μ ^ 2) := by
          rw [← mul_div_assoc]
          apply (le_div_iff₀ (sq_pos_of_pos hμ)).mpr
          nlinarith
        linarith [mul_nonneg (hdeleted a) (show 0 ≤ 4 / μ by positivity)]
      · have hdel : μ / 4 < deleted a := by linarith
        have hsecond : 1 ≤ deleted a * (4 / μ) := by
          rw [← mul_div_assoc]
          apply (le_div_iff₀ hμ).mpr
          nlinarith
        linarith [mul_nonneg (sq_nonneg (full a - μ))
          (show 0 ≤ 4 / μ ^ 2 by positivity)]
    · rw [ite_eq_right hbad]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
        (mul_nonneg (hdeleted a) (by positivity))
  have havg : finiteAverage (fun a => if full a - deleted a < μ / 4 then (1 : ℝ) else 0) ≤
      finiteAverage (fun a => (full a - μ) ^ 2 * (4 / μ ^ 2) + deleted a * (4 / μ)) := by
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hpoint a))
      (Nat.cast_nonneg _)
  have hscale (f : Ω → ℝ) (c : ℝ) :
      finiteAverage (fun a => f a * c) = finiteAverage f * c := by
    simp only [finiteAverage, ← Finset.sum_mul]
    ring
  rw [finiteAverage_add, hscale, hscale] at havg
  have hv := mul_le_mul_of_nonneg_right hvar (show 0 ≤ 4 / μ ^ 2 by positivity)
  have hm := mul_le_mul_of_nonneg_right hmean (show 0 ≤ 4 / μ by positivity)
  have hv' : θ * μ ^ 2 * (4 / μ ^ 2) = 4 * θ := by field_simp
  have hm' : b * μ * (4 / μ) = 4 * b := by field_simp
  rw [hv'] at hv
  rw [hm'] at hm
  linarith

/-- Lemma 8.1 for the concrete lattice quotient.  The sole local good-event
premise bounds the existing dual sinc series; neither the midpoint lower bound
nor its failure probability is an input. -/
theorem target_midpoint_failure (L6 : Literature.BoxPeriodization)
    (B : RationalBasis n) (hB : B.det ≠ 0) {δ ell η : ℚ}
    (hδ : 0 < δ) (hell : 0 < ell) (hη : 0 ≤ η)
    (hgrid : latticeSubgroup B ≤ Grid.grid n δ) (hellgrid : ell ∈ Grid.grid1 δ)
    (v : Fin n → ℚ) (hvgrid : v ∈ Grid.grid n δ)
    (hv : ∀ i, |v i| ≤ (1 + η) * ell) {θ : ℝ}
    (hTheta : Analysis.theta B ell ≤ θ) :
    ((gridShiftLaw B hB δ hδ hgrid).toOuterMeasure
      {a | (targetCount B δ ell v a : ℝ) < (ell : ℝ) ^ n / (4 * covolume B)}).toReal ≤
        4 * θ + 4 * n * η := by
  let := Grid.finite_gridQuotient B hB δ hδ hgrid
  let := Fintype.ofFinite (Grid.GridQuotient B δ)
  obtain ⟨m, hm⟩ := targetDeletionWidth_aligned hδ ((Grid.grid1 δ).zero_mem) hellgrid
  have hm' : ell = m * δ := by
    simpa only [targetDeletionWidth, abs_of_pos hell, sub_zero, max_eq_left hell.le] using hm
  let μ : ℝ := (ell : ℝ) ^ n / covolume B
  have hμ : 0 < μ := div_pos (pow_pos (by exact_mod_cast hell) _) (covolume_pos hB)
  have hvar : finiteAverage (fun a => ((boxCount B δ v ell a : ℝ) - μ) ^ 2) ≤ θ * μ ^ 2 := by
    rw [show μ = (ell : ℝ) ^ n / covolume B from rfl,
      finiteAverage_boxCount_variance L6 B hB hδ hgrid v m hm' hell]
    exact mul_le_mul_of_nonneg_right hTheta (sq_nonneg _)
  have hmean := finiteAverage_targetDeletedCount_le B hB hδ hell hη hgrid hellgrid v hvgrid hv
  have hf := finiteAverage_survivor_failure
    (fun a => (boxCount B δ v ell a : ℝ))
    (fun a => (targetDeletedCount B δ ell v a : ℝ)) hμ
    (fun _ => Nat.cast_nonneg _) hvar hmean
  have hcount (a : Grid.GridQuotient B δ) :
      (boxCount B δ v ell a : ℝ) - targetDeletedCount B δ ell v a =
        targetCount B δ ell v a := by
    have h := targetCount_add_deleted B δ ell v a
    have hc : (targetCount B δ ell v a : ℝ) + targetDeletedCount B δ ell v a =
      boxCount B δ v ell a := by exact_mod_cast h
    linarith
  have hevent : (fun a => if (boxCount B δ v ell a : ℝ) - targetDeletedCount B δ ell v a < μ / 4
      then (1 : ℝ) else 0) = (fun a => if (targetCount B δ ell v a : ℝ) <
        (ell : ℝ) ^ n / (4 * covolume B) then (1 : ℝ) else 0) := by
    funext a
    rw [hcount]
    have he : μ / 4 = (ell : ℝ) ^ n / (4 * covolume B) := by dsimp [μ]; ring
    rw [he]
  rw [hevent] at hf
  change ((Grid.uniformPMF (Grid.GridQuotient B δ)).toOuterMeasure _).toReal ≤ _
  rw [Superlattice.GoodEvent.pmf_event_probability]
  have hp := Grid.uniformPMF_expectation (Grid.GridQuotient B δ)
    (fun a => if (targetCount B δ ell v a : ℝ) < (ell : ℝ) ^ n / (4 * covolume B)
      then (1 : ℝ) else 0)
  have hp' : (∑ a : Grid.GridQuotient B δ,
      if (targetCount B δ ell v a : ℝ) < (ell : ℝ) ^ n / (4 * covolume B)
        then (Grid.uniformPMF (Grid.GridQuotient B δ) a).toReal else 0) =
      finiteAverage (fun a => if (targetCount B δ ell v a : ℝ) <
        (ell : ℝ) ^ n / (4 * covolume B) then (1 : ℝ) else 0) := by
    simpa only [mul_ite, mul_one, mul_zero, finiteAverage, Grid.uniformAverage] using hp
  change (∑ a : Grid.GridQuotient B δ, if (targetCount B δ ell v a : ℝ) <
    (ell : ℝ) ^ n / (4 * covolume B) then _ else 0) ≤ _
  rw [hp']
  simpa only [mul_assoc] using hf

/-- The full midpoint box fits both endpoint boxes at the correct scale.
Weak coordinate bounds on the target suffice, including equality at `R`. -/
theorem target_endpoints_mem_cube {δ ell R : ℚ} (hδ : 0 < δ)
    (hellR : ell ≤ R) (v : Fin n → ℚ) (hv : ∀ i, |v i| ≤ R)
    {x : Grid.grid n δ} (hx : x ∈ targetFullPoints δ ell v) :
    x.val ∈ cube R ∧ x.val - v ∈ cube R := by
  constructor <;> intro i <;> have hi := ((mem_targetFullPoints hδ v x).mp hx) i <;>
    have hv' := abs_le.mp (hv i)
  · constructor <;> linarith [hi.1, hi.2, hv'.1, hv'.2]
  · constructor <;> simp only [Pi.sub_apply] <;> linarith [hi.1, hi.2, hv'.1, hv'.2]

/-- The actual one-to-one relation used in shortest-difference extraction. -/
def targetPairs (B : RationalBasis n) (δ ell : ℚ) (v : Grid.grid n δ)
    (a : Grid.GridQuotient B δ) : Finset (Grid.grid n δ × Grid.grid n δ) :=
  ((targetPoints δ ell v.val).filter (fun x => Grid.classOf B δ x = a)).image
    (fun x => (x, x - v))

theorem targetPairs_card (B : RationalBasis n) (δ ell : ℚ) (v : Grid.grid n δ)
    (a : Grid.GridQuotient B δ) :
    (targetPairs B δ ell v a).card = targetCount B δ ell v.val a := by
  rw [targetPairs, Finset.card_image_of_injective]
  · rfl
  · intro x y hxy
    exact congrArg Prod.fst hxy

theorem targetPairs_fst_injective (B : RationalBasis n) (δ ell : ℚ)
    (v : Grid.grid n δ) (a : Grid.GridQuotient B δ) :
    Set.InjOn Prod.fst (↑(targetPairs B δ ell v a) : Set (Grid.grid n δ × Grid.grid n δ)) := by
  intro p hp q hq hpq
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
  simpa only [Prod.fst] using congrArg (fun x : Grid.grid n δ => (x, x - v)) hpq

theorem targetPairs_snd_injective (B : RationalBasis n) (δ ell : ℚ)
    (v : Grid.grid n δ) (a : Grid.GridQuotient B δ) :
    Set.InjOn Prod.snd (↑(targetPairs B δ ell v a) : Set (Grid.grid n δ × Grid.grid n δ)) := by
  intro p hp q hq hpq
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
  simp only [sub_left_injective hpq]

theorem targetPairs_difference (B : RationalBasis n) (δ ell : ℚ)
    (v : Grid.grid n δ) (a : Grid.GridQuotient B δ)
    {p : Grid.grid n δ × Grid.grid n δ} (hp : p ∈ targetPairs B δ ell v a) :
    p.1 - p.2 = v := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
  dsimp
  abel

/-- The relation lies in a common prescribed root coset; membership of the
target in the lattice implies equality of the two endpoint classes. -/
theorem targetPairs_coset (B : RationalBasis n) (δ ell : ℚ)
    (v : Grid.grid n δ) (hv : v.val ∈ lattice B) (a : Grid.GridQuotient B δ)
    {p : Grid.grid n δ × Grid.grid n δ} (hp : p ∈ targetPairs B δ ell v a) :
    Grid.classOf B δ p.1 = a ∧ Grid.classOf B δ p.2 = a := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  have hxa := (Finset.mem_filter.mp hx).2
  refine ⟨hxa, ?_⟩
  rw [← hxa, Grid.classOf_eq_iff]
  change x.val - v.val - x.val ∈ lattice B
  have he : x.val - v.val - x.val = -v.val := by abel
  rw [he]
  exact (latticeSubgroup B).neg_mem hv

theorem targetPairs_supported (B : RationalBasis n) {δ ell R : ℚ}
    (hδ : 0 < δ) (hellR : ell ≤ R) (v : Grid.grid n δ)
    (hv : ∀ i, |v.val i| ≤ R) (a : Grid.GridQuotient B δ)
    {p : Grid.grid n δ × Grid.grid n δ} (hp : p ∈ targetPairs B δ ell v a) :
    p.1.val ∈ cube R ∧ p.2.val ∈ cube R ∧
      targetCompatible ell p.1.val p.2.val := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  have hx' := (Finset.mem_filter.mp hx).1
  have hxfull := (Finset.mem_filter.mp hx').1
  have hc := (Finset.mem_filter.mp hx').2
  obtain ⟨hxl, hxr⟩ := target_endpoints_mem_cube hδ hellR v.val hv hxfull
  exact ⟨hxl, hxr, hc⟩

/-- A shortest vector at a correct scale satisfies the coordinate bound used
by the concrete midpoint argument. The scale is the existing T19 rational
candidate and its error is the existing T09/T19 `eta`. -/
theorem shortest_target_coordinate_bound {B : RationalBasis n} {v : Fin n → ℚ}
    (hv : IsShortestInfinity B v) {ell : ℚ}
    (hscale : shortestLength B ≤ (1 + Algorithm.eta n) * (ell : ℝ)) :
    ∀ i, |v i| ≤ (1 + Algorithm.rationalEta n) * ell := by
  intro i
  have hcoord : |(v i : ℝ)| ≤ infNorm v := by
    simpa only [← Rat.norm_cast_real, Real.norm_eq_abs, infNorm] using norm_le_pi_norm v i
  have he := hv.infNorm_eq_shortestLength
  exact_mod_cast (show |(v i : ℝ)| ≤
    (1 + (Algorithm.rationalEta n : ℝ)) * (ell : ℝ) by
      simpa only [Algorithm.rationalEta_eq] using (by linarith))

/-- The shortest-target instance has no extra norm or midpoint premise: the
coordinate condition is discharged from the actual shortest vector and the
correct-scale guarantee. The sampled lattice may be any superlattice of the
original lattice. -/
theorem shortest_target_midpoint_failure (L6 : Literature.BoxPeriodization)
    (B Γ : RationalBasis n) (hΓ : Γ.det ≠ 0) {δ ell : ℚ}
    (hδ : 0 < δ) (hell : 0 < ell)
    (hgrid : latticeSubgroup Γ ≤ Grid.grid n δ) (hellgrid : ell ∈ Grid.grid1 δ)
    (hsub : latticeSubgroup B ≤ latticeSubgroup Γ) (v : Fin n → ℚ)
    (hv : IsShortestInfinity B v)
    (hscale : shortestLength B ≤ (1 + Algorithm.eta n) * (ell : ℝ)) {θ : ℝ}
    (hTheta : Analysis.theta Γ ell ≤ θ) :
    ((gridShiftLaw Γ hΓ δ hδ hgrid).toOuterMeasure
      {a | (targetCount Γ δ ell v a : ℝ) < (ell : ℝ) ^ n / (4 * covolume Γ)}).toReal ≤
        4 * θ + 4 * n * Algorithm.eta n := by
  have hη : 0 ≤ Algorithm.rationalEta n := by unfold Algorithm.rationalEta; positivity
  have h := target_midpoint_failure L6 Γ hΓ hδ hell hη hgrid hellgrid v
    (hgrid (hsub hv.1)) (shortest_target_coordinate_bound hv hscale) hTheta
  simpa only [Algorithm.rationalEta_eq] using h

theorem shortest_targetPairs_supported {B : RationalBasis n} {δ ell : ℚ}
    (hδ : 0 < δ) (hell : 0 < ell) (Γ : RationalBasis n) (v : Grid.grid n δ)
    (hv : IsShortestInfinity B v.val)
    (hscale : shortestLength B ≤ (1 + Algorithm.eta n) * (ell : ℝ))
    (a : Grid.GridQuotient Γ δ) {p : Grid.grid n δ × Grid.grid n δ}
    (hp : p ∈ targetPairs Γ δ ell v a) :
    p.1.val ∈ cube (Algorithm.rationalWidth n ell 0) ∧
      p.2.val ∈ cube (Algorithm.rationalWidth n ell 0) ∧
      targetCompatible ell p.1.val p.2.val := by
  have hη : 0 ≤ Algorithm.rationalEta n := by unfold Algorithm.rationalEta; positivity
  have hR : Algorithm.rationalWidth n ell 0 = (1 + Algorithm.rationalEta n) * ell := by
    simp only [Algorithm.rationalWidth, pow_zero, mul_one]
  apply targetPairs_supported Γ hδ (show ell ≤ Algorithm.rationalWidth n ell 0 by
    rw [hR]; nlinarith) v ?_ a hp
  simpa only [hR] using shortest_target_coordinate_bound hv hscale

/-- A basis representing the actual sampled subgroup represents exactly its
Euclidean lattice as well. This is a representation bridge, not an additional
construction of a superlattice. -/
theorem sampled_basis_euclidean_eq (B Γ : RationalBasis n) (p : ℕ) (u : Fin n → ℤ)
    (hΓ : latticeSubgroup Γ = Superlattice.superlattice B p u) :
    euclideanLattice Γ = Superlattice.euclideanSuperlattice B p u := by
  unfold euclideanLattice latticeModule Superlattice.euclideanSuperlattice
  rw [hΓ]

/-- The determinant parameter of a basis of the sampled subgroup is the
actual fixed `covolume B / p` from T07. -/
theorem sampled_basis_covolume {p : ℕ} [Fact p.Prime]
    (B Γ : RationalBasis n) (hB : B.det ≠ 0) (hΓ : Γ.det ≠ 0)
    (u : GFH26a.V n p) (hu : u ≠ 0)
    (hrep : latticeSubgroup Γ = Superlattice.superlattice B p (Superlattice.sampleLift u)) :
    covolume Γ = covolume B / (p : ℝ) := by
  rw [← euclideanLattice_covolume Γ hΓ,
    sampled_basis_euclidean_eq B Γ p (Superlattice.sampleLift u) hrep]
  exact Superlattice.sample_covolume B hB u hu

/-- The actual prime-scale upper bound gives exactly the covolume lower bound
consumed by T19's target-mass estimate. -/
theorem sampled_basis_covolume_lower {p : ℕ} [Fact p.Prime]
    (B Γ : RationalBasis n) (hB : B.det ≠ 0) (hΓ : Γ.det ≠ 0)
    (u : GFH26a.V n p) (hu : u ≠ 0)
    (hrep : latticeSubgroup Γ = Superlattice.superlattice B p (Superlattice.sampleLift u))
    {ell : ℚ} (hell : 0 < ell)
    (hp : (p : ℝ) ≤ 4 * (Algorithm.primeTarget B ell : ℝ)) :
    (ell : ℝ)^n / (4 * (9/8 : ℝ)^n * 2^(4 * Algorithm.h n)) ≤ covolume Γ := by
  rw [Algorithm.primeTarget_real] at hp
  have he : 4 * ((9/8 : ℝ)^n * covolume B / (ell : ℝ)^n *
      2^(4 * Algorithm.h n)) =
      covolume B * (4 * (9/8 : ℝ)^n * 2^(4 * Algorithm.h n)) / (ell : ℝ)^n := by ring
  rw [he] at hp
  have hmul := (le_div_iff₀ (pow_pos (by exact_mod_cast hell) _)).mp hp
  rw [sampled_basis_covolume B Γ hB hΓ u hu hrep]
  apply (le_div_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos)).mpr
  calc
    (ell : ℝ)^n / (4 * (9/8 : ℝ)^n * 2^(4 * Algorithm.h n)) * p =
      (p : ℝ) * (ell : ℝ)^n / (4 * (9/8 : ℝ)^n * 2^(4 * Algorithm.h n)) := by ring
    _ ≤ covolume B := (div_le_iff₀ (by positivity)).mpr hmul

/-- T08's actual sampled dual mass is the existing T03 theta series of any
basis of the sampled subgroup. L6 is used only for the `toReal` identity. -/
theorem sampled_basis_theta (L6 : Literature.BoxPeriodization) (B Γ : RationalBasis n)
    (hΓ : Γ.det ≠ 0) (p : ℕ) (u : GFH26a.V n p) {R : ℝ} (hR : 0 < R)
    (hrep : latticeSubgroup Γ = Superlattice.superlattice B p (Superlattice.sampleLift u)) :
    Analysis.theta Γ R = Superlattice.GoodEvent.sampledTheta B p R u := by
  rw [← Analysis.thetaENNReal_toReal L6 Γ hΓ R hR,
    ← Superlattice.nonzeroMass_sinc_eq_thetaENNReal Γ hΓ R,
    sampled_basis_euclidean_eq B Γ p (Superlattice.sampleLift u) hrep]

end LinftySVP.Geometry
