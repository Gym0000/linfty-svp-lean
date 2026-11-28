import LinftySVP.Moments.Basic
import LinftySVP.Grid.Quotient
import LinftySVP.Geometry.TerminalCorrelation
import LinftySVP.Superlattice.Labels

/-!
# Occurrence reports and the shared root coset

The two lists use a product law only after their common root coset has been
fixed.  The outer law samples that coset once.  Counts are counts of occurrence
IDs, so equal vector values in different positions are never identified.
-/

noncomputable section

open scoped BigOperators Classical

namespace LinftySVP.Search

open Moments

variable {α C : Type*}

/-- Every pair of positions is counted, including equal values and the zero
difference.  The two lists have separate occurrence ID types. -/
def reportCount (rel : α → α → Prop) (L M : OccurrenceList α) : ℕ :=
  ∑ i, ∑ j, if rel (L.value i) (M.value j) then 1 else 0

/-- The same count grouped by vector values, retaining their multiplicities. -/
def valueReportCount (s : Finset α) (rel : α → α → Prop)
    (L M : OccurrenceList α) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s,
    if rel x y then (L.count x : ℝ) * M.count y else 0

/-- The number of allowed vector-value pairs, before occurrence intensities. -/
def reportSites (s : Finset α) (rel : α → α → Prop) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, if rel x y then 1 else 0

theorem sum_count_mul (L : OccurrenceList α) (s : Finset α)
    (hs : L.SupportedOn (s : Set α)) (f : α → ℝ) :
    (∑ x ∈ s, (L.count x : ℝ) * f x) = ∑ i, f (L.value i) := by
  simp_rw [OccurrenceList.count_eq_sum, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, one_mul, zero_mul]
  simp [show L.value i ∈ s from hs i]

theorem valueReportCount_eq_reportCount (s : Finset α) (rel : α → α → Prop)
    (L M : OccurrenceList α) (hL : L.SupportedOn (s : Set α))
    (hM : M.SupportedOn (s : Set α)) :
    valueReportCount s rel L M = (reportCount rel L M : ℝ) := by
  have hinner (x : α) :
      (∑ y ∈ s, if rel x y then (L.count x : ℝ) * M.count y else 0) =
        (L.count x : ℝ) * ∑ j, if rel x (M.value j) then 1 else 0 := by
    calc
      _ = (L.count x : ℝ) *
          ∑ y ∈ s, (M.count y : ℝ) * (if rel x y then 1 else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        split_ifs <;> simp
      _ = _ := by rw [sum_count_mul M s hM]
  unfold valueReportCount
  simp_rw [hinner]
  rw [sum_count_mul L s hL]
  simp [reportCount]

theorem expect_finset_sum {β I : Type*} (p : FiniteLaw β) (s : Finset I)
    (f : I → β → ℝ) :
    p.expect (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, p.expect (f i) := by
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_valueReportCount (p q : RandomList α) (s : Finset α)
    (rel : α → α → Prop) :
    (p.prod q).expect (fun LM => valueReportCount s rel LM.1 LM.2) =
      ∑ x ∈ s, ∑ y ∈ s,
        if rel x y then firstMoment p x * firstMoment q y else 0 := by
  unfold valueReportCount
  rw [expect_finset_sum]
  simp_rw [expect_finset_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : rel x y
  · simp only [h, ite_true]
    exact p.expect_prod_mul q (fun L => (L.count x : ℝ))
      (fun M => (M.count y : ℝ))
  · simp [h]

/-- Private independence converts occurrence multiplicities into the product
of the two first moments.  No distinct-value or distinct-position condition is
imposed across the two different lists. -/
theorem expect_reportCount (p q : RandomList α) (s : Finset α)
    (rel : α → α → Prop)
    (hp : ∀ L ∈ p.support, L.SupportedOn (s : Set α))
    (hq : ∀ M ∈ q.support, M.SupportedOn (s : Set α)) :
    (p.prod q).expect (fun LM => (reportCount rel LM.1 LM.2 : ℝ)) =
      ∑ x ∈ s, ∑ y ∈ s,
        if rel x y then firstMoment p x * firstMoment q y else 0 := by
  rw [← expect_valueReportCount p q s rel, FiniteLaw.expect_prod,
    FiniteLaw.expect_prod]
  apply p.expect_congr
  intro L hL
  apply q.expect_congr
  intro M hM
  exact (valueReportCount_eq_reportCount s rel L M (hp L hL) (hq M hM)).symm

/-- First-moment data for a list conditioned on one common class.  This is
strictly weaker than a factorial-moment invariant: terminal report counting
needs only conditional intensity and independent private list randomness. -/
structure ConditionalIntensity (p : C → RandomList α) (s : Finset α)
    (cls : α → C) (A : ℝ) : Prop where
  supported : ∀ c, ∀ L ∈ (p c).support,
    L.SupportedOn ((s.filter (fun x => cls x = c)) : Set α)
  mean_eq : ∀ c, ∀ x ∈ s,
    firstMoment (p c) x = if cls x = c then A else 0

theorem ConditionalIntensity.of_conditionalMomentBounds
    {p : C → RandomList α} {s : Finset α} {cls : α → C} {A K : ℝ}
    (h : ConditionalMomentBounds p cls s A K) :
    ConditionalIntensity p s cls A := by
  refine ⟨fun c => (h c).supported, ?_⟩
  intro c x hx
  by_cases hc : cls x = c
  · simpa only [hc, ite_true] using (h c).mean_eq x (by simp [hx, hc])
  · simpa only [hc, ite_false] using (h c).mean_eq_zero_outside
      (by simp [hc])

/-- The actual conditional-independent experiment: choose one root class,
then use independent private randomness for the two lists at that class. -/
def sharedRootLaw (root : FiniteLaw C) (left right : C → RandomList α) :
    FiniteLaw (OccurrenceList α × OccurrenceList α) :=
  root.bind (fun c => (left c).prod (right c))

theorem expect_reportCount_fixed_class
    (left right : C → RandomList α) (s : Finset α) (cls : α → C)
    (A B : ℝ) (hleft : ConditionalIntensity left s cls A)
    (hright : ConditionalIntensity right s cls B)
    (rel : α → α → Prop) (c : C) :
    ((left c).prod (right c)).expect
        (fun LM => (reportCount rel LM.1 LM.2 : ℝ)) =
      A * B * ∑ x ∈ s, ∑ y ∈ s,
        if rel x y ∧ cls x = c ∧ cls y = c then 1 else 0 := by
  rw [expect_reportCount (left c) (right c) s rel]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [hleft.mean_eq c x hx, hright.mean_eq c y hy]
    by_cases hr : rel x y <;> by_cases hx' : cls x = c <;>
      by_cases hy' : cls y = c <;> simp [hr, hx', hy']
  · intro L hL i
    exact (Finset.mem_filter.mp (hleft.supported c L hL i)).1
  · intro M hM i
    exact (Finset.mem_filter.mp (hright.supported c M hM i)).1

/-- A pair whose values have the same class can belong to precisely one
common class, hence the uniform outer average contributes only one inverse
cardinality. -/
theorem uniformAverage_shared_class [Fintype C] (s : Finset α)
    (cls : α → C) (rel : α → α → Prop)
    (hrel : ∀ x ∈ s, ∀ y ∈ s, rel x y → cls x = cls y) :
    Grid.uniformAverage C (fun c =>
      ∑ x ∈ s, ∑ y ∈ s,
        if rel x y ∧ cls x = c ∧ cls y = c then (1 : ℝ) else 0) =
      reportSites s rel / Fintype.card C := by
  unfold Grid.uniformAverage reportSites
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hr : rel x y
  · have hxy := hrel x hx y hy hr
    simp [hr, ← hxy]
  · simp [hr]

/-- Exact expectation under one uniform root class, with conditional private
independence.  In particular the denominator is not squared. -/
theorem expect_sharedRootLaw_uniform [Fintype C] [Nonempty C]
    (left right : C → RandomList α) (s : Finset α) (cls : α → C)
    (A B : ℝ) (hleft : ConditionalIntensity left s cls A)
    (hright : ConditionalIntensity right s cls B)
    (rel : α → α → Prop)
    (hrel : ∀ x ∈ s, ∀ y ∈ s, rel x y → cls x = cls y) :
    (sharedRootLaw (FiniteLaw.ofFintype (Grid.uniformPMF C)) left right).expect
        (fun LM => (reportCount rel LM.1 LM.2 : ℝ)) =
      A * B * (reportSites s rel / Fintype.card C) := by
  rw [sharedRootLaw, FiniteLaw.expect_bind]
  simp_rw [expect_reportCount_fixed_class left right s cls A B hleft hright rel]
  rw [FiniteLaw.expect_const_mul, FiniteLaw.expect_uniform
    (Grid.uniformPMF C) (Grid.uniformPMF_apply C)]
  exact congrArg (fun z => A * B * z)
    (uniformAverage_shared_class s cls rel hrel)

/-- The determinant normalization for the genuine grid quotient. The root
class is sampled once, so the factor is `δ^n / covolume G`. -/
theorem expect_sharedRootLaw_grid {n : ℕ} (G : RationalBasis n)
    (hG : G.det ≠ 0) (δ : ℚ) (hδ : 0 < δ)
    (hgrid : latticeSubgroup G ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient G δ)]
    (left right : Grid.GridQuotient G δ → RandomList (Grid.grid n δ))
    (s : Finset (Grid.grid n δ)) (A B : ℝ)
    (hleft : ConditionalIntensity left s (Grid.classOf G δ) A)
    (hright : ConditionalIntensity right s (Grid.classOf G δ) B)
    (rel : Grid.grid n δ → Grid.grid n δ → Prop)
    (hrel : ∀ x ∈ s, ∀ y ∈ s, rel x y →
      (x : Fin n → ℚ) - y ∈ lattice G) :
    (sharedRootLaw
      (FiniteLaw.ofFintype (Grid.uniformPMF (Grid.GridQuotient G δ)))
      left right).expect
        (fun LM => (reportCount rel LM.1 LM.2 : ℝ)) =
      A * B * ((δ : ℝ) ^ n / covolume G) * reportSites s rel := by
  rw [expect_sharedRootLaw_uniform left right s (Grid.classOf G δ) A B
    hleft hright rel (fun x hx y hy hr =>
      (Grid.classOf_eq_iff G δ x y).mpr (hrel x hx y hy hr))]
  rw [← Nat.card_eq_fintype_card, Grid.card_gridQuotient G hG δ hδ hgrid]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- If report pairs differ by an original-lattice vector, both values are in
the same root coset modulo any containing superlattice. This is the bridge
used after the true T16 label equality has identified the original lattice. -/
theorem expect_sharedRootLaw_original_lattice {n : ℕ}
    (B G : RationalBasis n) (hG : G.det ≠ 0)
    (hBG : latticeSubgroup B ≤ latticeSubgroup G)
    (δ : ℚ) (hδ : 0 < δ) (hgrid : latticeSubgroup G ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient G δ)]
    (left right : Grid.GridQuotient G δ → RandomList (Grid.grid n δ))
    (s : Finset (Grid.grid n δ)) (Aleft Aright : ℝ)
    (hleft : ConditionalIntensity left s (Grid.classOf G δ) Aleft)
    (hright : ConditionalIntensity right s (Grid.classOf G δ) Aright)
    (rel : Grid.grid n δ → Grid.grid n δ → Prop)
    (hrel : ∀ x ∈ s, ∀ y ∈ s, rel x y →
      (x : Fin n → ℚ) - y ∈ lattice B) :
    (sharedRootLaw
      (FiniteLaw.ofFintype (Grid.uniformPMF (Grid.GridQuotient G δ)))
      left right).expect
        (fun LM => (reportCount rel LM.1 LM.2 : ℝ)) =
      Aleft * Aright * ((δ : ℝ) ^ n / covolume G) * reportSites s rel := by
  exact expect_sharedRootLaw_grid G hG δ hδ hgrid left right s Aleft Aright
    hleft hright rel (fun x hx y hy hr => hBG (hrel x hx y hy hr))

end LinftySVP.Search

namespace LinftySVP.Search

open Moments
open Geometry.TerminalCorrelation

variable {n p : ℕ}

/-- The finite terminal box, as points of the existing grid subgroup. -/
def terminalSites (δ R : ℚ) : Finset (Grid.grid n δ) :=
  (outerBox δ R).subtype (fun x => x ∈ Grid.grid n δ)

@[simp] theorem mem_terminalSites (δ R : ℚ) (x : Grid.grid n δ) :
    x ∈ terminalSites δ R ↔ (x : Fin n → ℚ) ∈ outerBox δ R := by
  simp [terminalSites]

theorem outerBox_mem_grid {δ R : ℚ} (hδ : 0 < δ) {x : Fin n → ℚ}
    (hx : x ∈ outerBox δ R) : x ∈ Grid.grid n δ := by
  have hx' := (Grid.mem_boxPoints hδ).mp hx
  simpa only [Grid.mem_translatedGrid, sub_zero] using hx'.1

theorem sum_terminalSites {δ R : ℚ} (hδ : 0 < δ) (f : (Fin n → ℚ) → ℝ) :
    (∑ x ∈ terminalSites (n := n) δ R, f (x : Fin n → ℚ)) =
      ∑ x ∈ outerBox δ R, f x := by
  apply Finset.sum_bij (s := terminalSites (n := n) δ R) (t := outerBox (n := n) δ R)
    (fun (x : Grid.grid n δ) _ => (x : Fin n → ℚ))
  · intro x hx
    exact (mem_terminalSites δ R x).mp hx
  · intro x hx y hy hxy
    exact Subtype.ext hxy
  · intro x hx
    exact ⟨⟨x, outerBox_mem_grid hδ hx⟩, (mem_terminalSites _ _ _).mpr hx, rfl⟩
  · intro x hx
    rfl

/-- The lattice formulation is used only as an intermediate relation. The
actual report observable below compares T16's stored scalar labels. -/
def latticeReportRel (B : RationalBasis n) (δ R ell : ℚ)
    (x y : Grid.grid n δ) : Prop :=
  CompatibleND δ R ell (x : Fin n → ℚ) (y : Fin n → ℚ) ∧
    (x : Fin n → ℚ) - (y : Fin n → ℚ) ∈ lattice B

theorem reportSites_terminalSites (B : RationalBasis n) {δ R ell : ℚ}
    (hδ : 0 < δ) :
    reportSites (terminalSites δ R) (latticeReportRel B δ R ell) =
      (freePairs B δ R ell).card := by
  unfold reportSites latticeReportRel
  have hin (x : Grid.grid n δ) :
      (∑ y ∈ terminalSites (n := n) δ R,
        if CompatibleND δ R ell (x : Fin n → ℚ) (y : Fin n → ℚ) ∧
          (x : Fin n → ℚ) - (y : Fin n → ℚ) ∈ lattice B
        then (1 : ℝ) else 0) =
      ∑ y ∈ outerBox δ R,
        if CompatibleND δ R ell (x : Fin n → ℚ) y ∧ (x : Fin n → ℚ) - y ∈ lattice B
        then 1 else 0 := by
    exact sum_terminalSites (R := R) hδ (fun y =>
      if CompatibleND δ R ell (x : Fin n → ℚ) y ∧
        (x : Fin n → ℚ) - y ∈ lattice B then 1 else 0)
  calc
    _ = ∑ x ∈ terminalSites (n := n) δ R, ∑ y ∈ outerBox δ R,
        if CompatibleND δ R ell (x : Fin n → ℚ) y ∧
          (x : Fin n → ℚ) - y ∈ lattice B then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      convert hin x using 1
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : CompatibleND δ R ell (x : Fin n → ℚ) (y : Fin n → ℚ) ∧
          (x : Fin n → ℚ) - (y : Fin n → ℚ) ∈ lattice B <;> simp [h]
    _ = ∑ x ∈ outerBox (n := n) δ R, ∑ y ∈ outerBox δ R,
        if CompatibleND δ R ell x y ∧ x - y ∈ lattice B then (1 : ℝ) else 0 :=
      sum_terminalSites hδ (fun x => ∑ y ∈ outerBox δ R,
        if CompatibleND δ R ell x y ∧ x - y ∈ lattice B then (1 : ℝ) else 0)
    _ = _ := by
      simp only [freePairs, Finset.card_eq_sum_ones, Finset.sum_filter,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact (Finset.sum_product (outerBox δ R) (outerBox δ R)
        (fun p : (Fin n → ℚ) × (Fin n → ℚ) =>
          if CompatibleND δ R ell p.1 p.2 ∧ p.1 - p.2 ∈ lattice B
          then (1 : ℝ) else 0)).symm

/-- A mathematical representative of the one sampled root class. Choosing
this representative supplies no algorithm or enumeration cost claim. -/
def terminalRoot (G : RationalBasis n) (δ : ℚ) (c : Grid.GridQuotient G δ) :
    Grid.grid n δ :=
  Classical.choose (Grid.classOf_surjective G δ c)

@[simp] theorem classOf_terminalRoot (G : RationalBasis n) (δ : ℚ)
    (c : Grid.GridQuotient G δ) : Grid.classOf G δ (terminalRoot G δ c) = c :=
  Classical.choose_spec (Grid.classOf_surjective G δ c)

theorem terminalRoot_sub_mem (B G : RationalBasis n) (u : Fin n → ℤ)
    (hΓ : latticeSubgroup G = Superlattice.superlattice B p u)
    (δ : ℚ) (c : Grid.GridQuotient G δ) (x : Grid.grid n δ)
    (hx : Grid.classOf G δ x = c) :
    (x : Fin n → ℚ) - terminalRoot G δ c ∈ Superlattice.superlattice B p u := by
  rw [← hΓ]
  exact (Grid.classOf_eq_iff G δ x (terminalRoot G δ c)).mp
    (hx.trans (classOf_terminalRoot G δ c).symm)

/-- Actual terminal compatibility and equality of the one-field-element T16
labels, both relative to the same root. -/
def scalarReportRel (B : RationalBasis n) (p : ℕ) (u : Fin n → ℤ) (j : Fin n)
    (z : Fin n → ℚ) (δ R ell : ℚ) (x y : Grid.grid n δ) : Prop :=
  CompatibleND δ R ell (x : Fin n → ℚ) (y : Fin n → ℚ) ∧
    Superlattice.rootScalarLabel B p u j z (x : Fin n → ℚ) =
      Superlattice.rootScalarLabel B p u j z (y : Fin n → ℚ)

theorem scalarReportRel_iff [Fact p.Prime] (B G : RationalBasis n)
    (hB : B.det ≠ 0) (u : Fin n → ℤ) (j : Fin n)
    (hj : (u j : ZMod p) ≠ 0)
    (hΓ : latticeSubgroup G = Superlattice.superlattice B p u)
    (δ R ell : ℚ) (c : Grid.GridQuotient G δ) (x y : Grid.grid n δ)
    (hx : Grid.classOf G δ x = c) (hy : Grid.classOf G δ y = c) :
    scalarReportRel B p u j (terminalRoot G δ c) δ R ell x y ↔
      latticeReportRel B δ R ell x y := by
  unfold scalarReportRel latticeReportRel
  rw [Superlattice.rootScalarLabel_eq_iff B hB u j hj]
  · exact terminalRoot_sub_mem B G u hΓ δ c x hx
  · exact terminalRoot_sub_mem B G u hΓ δ c y hy

theorem reportCount_congr {α : Type*} (rel rel' : α → α → Prop)
    (L M : OccurrenceList α)
    (h : ∀ i j, rel (L.value i) (M.value j) ↔ rel' (L.value i) (M.value j)) :
    reportCount rel L M = reportCount rel' L M := by
  unfold reportCount
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h i j]

/-- Keep the common root in the random outcome so the observable can use
the actual rooted scalar labels. There is one root draw and two private laws. -/
def rootedTerminalLaw (G : RationalBasis n) (δ : ℚ)
    [Fintype (Grid.GridQuotient G δ)]
    (left right : Grid.GridQuotient G δ → RandomList (Grid.grid n δ)) :
    FiniteLaw (Grid.GridQuotient G δ ×
      (OccurrenceList (Grid.grid n δ) × OccurrenceList (Grid.grid n δ))) :=
  (FiniteLaw.ofFintype (Grid.uniformPMF (Grid.GridQuotient G δ))).bind
    (fun c => ((left c).prod (right c)).map (fun LM => (c, LM)))

/-- The actual report count compares stored T16 labels and two-class
coordinate compatibility, on every occurrence ID pair. -/
def terminalReportCount (B G : RationalBasis n) (p : ℕ) (u : Fin n → ℤ)
    (j : Fin n) (δ R ell : ℚ)
    (sample : Grid.GridQuotient G δ ×
      (OccurrenceList (Grid.grid n δ) × OccurrenceList (Grid.grid n δ))) : ℕ :=
  reportCount (scalarReportRel B p u j (terminalRoot G δ sample.1) δ R ell)
    sample.2.1 sample.2.2

theorem expect_terminalReportCount_eq [Fact p.Prime]
    (B G : RationalBasis n) (hB : B.det ≠ 0) (hG : G.det ≠ 0)
    (u : Fin n → ℤ) (j : Fin n) (hj : (u j : ZMod p) ≠ 0)
    (hΓ : latticeSubgroup G = Superlattice.superlattice B p u)
    (δ R ell : ℚ) (hδ : 0 < δ) (hgrid : latticeSubgroup G ≤ Grid.grid n δ)
    [Fintype (Grid.GridQuotient G δ)]
    (left right : Grid.GridQuotient G δ → RandomList (Grid.grid n δ))
    (Aleft Aright : ℝ)
    (hleft : ConditionalIntensity left (terminalSites δ R) (Grid.classOf G δ) Aleft)
    (hright : ConditionalIntensity right (terminalSites δ R) (Grid.classOf G δ) Aright) :
    (rootedTerminalLaw G δ left right).expect
        (fun sample => (terminalReportCount B G p u j δ R ell sample : ℝ)) =
      Aleft * Aright * ((δ : ℝ) ^ n / covolume G) *
        (freePairs B δ R ell).card := by
  have hBG : latticeSubgroup B ≤ latticeSubgroup G := by
    rw [hΓ]
    exact Superlattice.lattice_le_superlattice B p u
  have he :
      (rootedTerminalLaw G δ left right).expect
          (fun sample => (terminalReportCount B G p u j δ R ell sample : ℝ)) =
      (sharedRootLaw
        (FiniteLaw.ofFintype (Grid.uniformPMF (Grid.GridQuotient G δ)))
        left right).expect
          (fun LM => (reportCount (latticeReportRel B δ R ell) LM.1 LM.2 : ℝ)) := by
    rw [rootedTerminalLaw, sharedRootLaw, FiniteLaw.expect_bind, FiniteLaw.expect_bind]
    apply FiniteLaw.expect_congr
    intro c hc
    rw [FiniteLaw.expect_map, FiniteLaw.expect_prod, FiniteLaw.expect_prod]
    apply (left c).expect_congr
    intro L hL
    apply (right c).expect_congr
    intro M hM
    change (reportCount (scalarReportRel B p u j (terminalRoot G δ c) δ R ell)
      L M : ℝ) = (reportCount (latticeReportRel B δ R ell) L M : ℝ)
    congr 1
    apply reportCount_congr
    intro i k
    have hi : Grid.classOf G δ (L.value i) = c := by
      have hs := hleft.supported c L hL i
      have hs' : L.value i ∈ terminalSites δ R ∧ Grid.classOf G δ (L.value i) = c := by
        simpa only [Finset.mem_coe, Finset.mem_filter] using hs
      exact hs'.2
    have hk : Grid.classOf G δ (M.value k) = c := by
      have hs := hright.supported c M hM k
      have hs' : M.value k ∈ terminalSites δ R ∧ Grid.classOf G δ (M.value k) = c := by
        simpa only [Finset.mem_coe, Finset.mem_filter] using hs
      exact hs'.2
    exact scalarReportRel_iff B G hB u j hj hΓ δ R ell c _ _ hi hk
  rw [he, expect_sharedRootLaw_original_lattice B G hG hBG δ hδ hgrid
    left right (terminalSites δ R) Aleft Aright hleft hright
    (latticeReportRel B δ R ell) (fun x hx y hy h => h.2),
    reportSites_terminalSites B hδ]

/-- The full scalar-label occurrence report bound. It includes `w = 0` and
all repeated vector values, and uses the original lattice's separation. -/
theorem expect_terminalReportCount_le [Fact p.Prime]
    (B G : RationalBasis n) (hB : B.det ≠ 0) (hG : G.det ≠ 0)
    (u : Fin n → ℤ) (j : Fin n) (hj : (u j : ZMod p) ≠ 0)
    (hΓ : latticeSubgroup G = Superlattice.superlattice B p u)
    (δ R ell : ℚ) (hδ : 0 < δ) (ha : Aligned δ R ell)
    (hell : 0 < ell) (hR : ell / 2 ≤ R)
    (hgrid : latticeSubgroup G ≤ Grid.grid n δ)
    (hshort : ∀ w ∈ lattice B, w ≠ 0 → (ell : ℝ) ≤ infNorm w)
    [Fintype (Grid.GridQuotient G δ)]
    (left right : Grid.GridQuotient G δ → RandomList (Grid.grid n δ)) (A0 : ℝ)
    (hleft : ConditionalIntensity left (terminalSites δ R) (Grid.classOf G δ) A0)
    (hright : ConditionalIntensity right (terminalSites δ R) (Grid.classOf G δ) A0) :
    (rootedTerminalLaw G δ left right).expect
        (fun sample => (terminalReportCount B G p u j δ R ell sample : ℝ)) ≤
      A0 ^ 2 / covolume G * (4 * (R : ℝ) - ell) ^ n := by
  rw [expect_terminalReportCount_eq B G hB hG u j hj hΓ δ R ell hδ hgrid
    left right A0 A0 hleft hright]
  calc
    _ = A0 ^ 2 / covolume G *
        ((δ : ℝ) ^ n * (freePairs B δ R ell).card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (freePairs_mass_le hδ ha hell hR B hshort)
      (div_nonneg (sq_nonneg A0) (covolume_pos hG).le)

/-- Cost balance after substituting the usual terminal intensity. The
`3^n` follows from the proved scalar inequality, with all prefactors exposed. -/
theorem expect_terminalReportCount_cost [Fact p.Prime]
    (B G : RationalBasis n) (hB : B.det ≠ 0) (hG : G.det ≠ 0)
    (u : Fin n → ℤ) (j : Fin n) (hj : (u j : ZMod p) ≠ 0)
    (hΓ : latticeSubgroup G = Superlattice.superlattice B p u)
    (δ R ell : ℚ) (hδ : 0 < δ) (ha : Aligned δ R ell)
    (hell : 0 < ell) (hR : ell ≤ R)
    (hgrid : latticeSubgroup G ≤ Grid.grid n δ)
    (hshort : ∀ w ∈ lattice B, w ≠ 0 → (ell : ℝ) ≤ infNorm w)
    [Fintype (Grid.GridQuotient G δ)]
    (left right : Grid.GridQuotient G δ → RandomList (Grid.grid n δ)) (N : ℝ)
    (hleft : ConditionalIntensity left (terminalSites δ R) (Grid.classOf G δ)
      (N * covolume G / (2 * (R : ℝ)) ^ n))
    (hright : ConditionalIntensity right (terminalSites δ R) (Grid.classOf G δ)
      (N * covolume G / (2 * (R : ℝ)) ^ n)) :
    (rootedTerminalLaw G δ left right).expect
        (fun sample => (terminalReportCount B G p u j δ R ell sample : ℝ)) ≤
      (N ^ 2 * covolume G / ((4 : ℝ) ^ n * (ell : ℝ) ^ n)) * (3 : ℝ) ^ n := by
  calc
    _ ≤ (N * covolume G / (2 * (R : ℝ)) ^ n) ^ 2 / covolume G *
        (4 * (R : ℝ) - ell) ^ n :=
      expect_terminalReportCount_le B G hB hG u j hj hΓ δ R ell hδ ha hell
        (by linarith) hgrid hshort left right _ hleft hright
    _ ≤ _ := root_intensity_cost_balance
      (by exact_mod_cast hell) (by exact_mod_cast hR) (covolume_pos hG) n

end LinftySVP.Search
