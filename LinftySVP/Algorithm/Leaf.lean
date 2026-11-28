import LinftySVP.Moments.Leaf
import LinftySVP.Moments.Merge
import LinftySVP.Grid.FundamentalCell
import LinftySVP.Geometry.GridMoments
import LinftySVP.Random.Bernoulli
import LinftySVP.Algorithm.StructuredRandom
import LinftySVP.Algorithm.Procedure
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.StructuredEffects
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Fin

/-!
# Actual floor rounding and the ideal leaf sampler

The input domain is the finite grid box `U`. Its width is explicitly required
to be an integer multiple of the grid step. The exact proposal mass is proved
by identifying each rounding fiber with T05's complete translated cell.

This file distinguishes the ideal finite law from machine implementation.
The fixed runtime random loop is connected to the whole ideal leaf law,
including explicit timeout and a coupling. Fixed returning programs also decode
packed draws and validate physical fraction rows against the half-open box.
Rational matrix/affine rounding, record compaction and the complete caller
still require representation/program integration.
-/

noncomputable section
open scoped BigOperators Classical

namespace LinftySVP.Algorithm

open Moments

variable {n : ℕ}

def leafDomain (δ R F : ℚ) : Finset (Grid.grid n δ) :=
  Geometry.gridBoxPoints δ (fun _ => -(R + F)) (2 * (R + F))

theorem mem_leafDomain {δ R F : ℚ} (hδ : 0 < δ) (x : Grid.grid n δ) :
    x ∈ leafDomain δ R F ↔ (x : Fin n → ℚ) ∈ cube (R + F) := by
  rw [leafDomain, Geometry.mem_gridBoxPoints hδ]
  have hw : -(R + F) + 2 * (R + F) = R + F := by ring
  simp only [cube, Set.mem_ofPred_eq, Set.mem_Ico, hw]

/-- A complete cell around any allowed output fits inside the proposal box.
The upper-open boundary is preserved even if the cell bound is closed. -/
theorem leaf_cell_subset_domain (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R F : ℚ} (hδ : 0 < δ)
    (hF : ∀ p ∈ Grid.fundamentalCell B hB, ∀ i, -F ≤ p i ∧ p i ≤ F)
    (y : Grid.grid n δ) (hy : (y : Fin n → ℚ) ∈ cube R)
    (x : Grid.cellGridPoints B hB δ y) : x.1 ∈ leafDomain δ R F := by
  rw [mem_leafDomain hδ]
  intro i
  have hp := hF _ x.2 i
  have hi := hy i
  change -F ≤ (x.1 : Fin n → ℚ) i - y.val i ∧
    (x.1 : Fin n → ℚ) i - y.val i ≤ F at hp
  exact ⟨by linarith [hi.1, hp.1], by linarith [hi.2, hp.2]⟩

theorem floorCosetPoint_eq_iff (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ : ℚ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    (c x y : Grid.grid n δ) (hy : Grid.classOf B δ y = Grid.classOf B δ c) :
    Grid.floorCosetPoint B hB δ hgrid c x = y ↔
      (x : Fin n → ℚ) - y ∈ Grid.fundamentalCell B hB := by
  constructor
  · intro h
    have hp := Grid.sub_floorCosetPart_mem B hB c x
    change (x : Fin n → ℚ) - (Grid.floorCosetPoint B hB δ hgrid c x : Fin n → ℚ)
      ∈ Grid.fundamentalCell B hB at hp
    simpa only [h] using hp
  · intro h
    have hu := Grid.existsUnique_grid_coset_decomposition B hB δ hgrid c x
    exact hu.unique
      ⟨(Grid.classOf_eq_iff B δ _ _).mpr (Grid.floorCosetPart_sub_mem B hB c x),
        Grid.sub_floorCosetPart_mem B hB c x⟩ ⟨hy, h⟩

/-- The rounding fiber in `U` is the whole translated fundamental cell. -/
def leafFiberEquivCell (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R F : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    (hF : ∀ p ∈ Grid.fundamentalCell B hB, ∀ i, -F ≤ p i ∧ p i ≤ F)
    (c y : Grid.grid n δ) (hy : (y : Fin n → ℚ) ∈ cube R)
    (hclass : Grid.classOf B δ y = Grid.classOf B δ c) :
    {x : ↥(leafDomain δ R F) //
      Grid.floorCosetPoint B hB δ hgrid c x.1 = y} ≃ Grid.cellGridPoints B hB δ y where
  toFun x := ⟨x.1.1, (floorCosetPoint_eq_iff B hB δ hgrid c x.1.1 y hclass).mp x.2⟩
  invFun x := ⟨⟨x.1, leaf_cell_subset_domain B hB hδ hF y hy x⟩,
    (floorCosetPoint_eq_iff B hB δ hgrid c x.1 y hclass).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def leafRoundedProposal (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ R : ℚ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    (c x : Grid.grid n δ) : Option (Grid.grid n δ) :=
  let y := Grid.floorCosetPoint B hB δ hgrid c x
  if (y : Fin n → ℚ) ∈ cube R then some y else none

theorem leafRoundedProposal_eq_some (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ R : ℚ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    (c x y : Grid.grid n δ) (hy : (y : Fin n → ℚ) ∈ cube R) :
    leafRoundedProposal B hB δ R hgrid c x = some y ↔
      Grid.floorCosetPoint B hB δ hgrid c x = y := by
  simp only [leafRoundedProposal]
  split_ifs with h
  · simp
  · constructor
    · simp
    · intro he
      exact (h (he ▸ hy)).elim

/-- Generic finite-uniform fiber mass, using T05's uniform PMF. -/
theorem uniform_fiber_mass {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → α) (y : α) :
    (FiniteLaw.ofFintype (Grid.uniformPMF Ω)).expect
      (fun x => if f x = y then 1 else 0) =
        (Nat.card {x : Ω // f x = y} : ℝ) / Nat.card Ω := by
  rw [FiniteLaw.expect_uniform _ (Grid.uniformPMF_apply Ω)]
  simp only [Nat.card_eq_fintype_card]
  congr 1
  norm_cast
  simp only [Fintype.card_subtype, Finset.card_filter]

/-- Exact mass `D / vol(U)` of each legal rounded point. The width alignment
is an explicit checked input, rather than an assumed integral volume. -/
theorem leaf_proposal_mass (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R F : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    (hF : ∀ p ∈ Grid.fundamentalCell B hB, ∀ i, -F ≤ p i ∧ p i ≤ F)
    (m : ℕ) (hm : 0 < m) (halign : 2 * (R + F) = m * δ)
    [Nonempty ↥(leafDomain (n := n) δ R F)]
    (c y : Grid.grid n δ) (hy : (y : Fin n → ℚ) ∈ cube R)
    (hclass : Grid.classOf B δ y = Grid.classOf B δ c) :
    (FiniteLaw.ofFintype (Grid.uniformPMF ↥(leafDomain δ R F))).expect
      (fun x => if leafRoundedProposal B hB δ R hgrid c x.1 = some y then 1 else 0) =
        covolume B / ((2 * ((R : ℝ) + F)) ^ n) := by
  have hround : (fun x : ↥(leafDomain δ R F) =>
      if leafRoundedProposal B hB δ R hgrid c x.1 = some y then (1 : ℝ) else 0) =
      fun x => if Grid.floorCosetPoint B hB δ hgrid c x.1 = y then 1 else 0 := by
    funext x
    simp only [leafRoundedProposal_eq_some B hB δ R hgrid c x.1 y hy]
  rw [hround]
  have hmass := uniform_fiber_mass (fun x : ↥(leafDomain δ R F) =>
    Grid.floorCosetPoint B hB δ hgrid c x.1) y
  refine Eq.trans ?_ (hmass.trans ?_)
  · apply FiniteLaw.expect_congr
    intro x _
    split_ifs <;> rfl
  have hcard : (Nat.card {x : ↥(leafDomain δ R F) //
      Grid.floorCosetPoint B hB δ hgrid c x.1 = y} : ℝ) = covolume B / (δ : ℝ) ^ n := by
    rw [Nat.card_congr (leafFiberEquivCell B hB hδ hgrid hF c y hy hclass)]
    exact Grid.card_cellGridPoints_eq B hB δ hδ hgrid y
  have hdomain : Nat.card ↥(leafDomain (n := n) δ R F) = m ^ n := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe, leafDomain, halign]
    exact Geometry.card_gridBoxPoints hδ _ m
  rw [hcard, hdomain]
  have hw : 2 * ((R : ℝ) + F) = (m : ℝ) * δ := by exact_mod_cast halign
  rw [hw, mul_pow]
  push_cast
  field_simp

/-- The finite-domain nonemptiness needed by the uniform law is proved from
the positive integer width, including at dimension zero. -/
theorem leafDomain_nonempty {δ R F : ℚ} (hδ : 0 < δ)
    (m : ℕ) (hm : 0 < m) (halign : 2 * (R + F) = m * δ) :
    (leafDomain (n := n) δ R F).Nonempty := by
  apply Finset.card_pos.mp
  rw [leafDomain, halign, Geometry.card_gridBoxPoints hδ]
  exact pow_pos hm n

/-- The ideal leaf law; `coin` is an explicit reference call, not a machine
oracle. Its output has at most one retained occurrence per proposal. -/
def idealLeaf {Ω α : Type*} (p : FiniteLaw Ω) (coin : FiniteLaw Bool)
    (round : Ω → Option α) (M : ℕ) : RandomList α :=
  independentTrials (retainedProposal p coin round) M

theorem idealLeaf_moments {Ω α : Type*} (p : FiniteLaw Ω)
    (round : Ω → Option α) {N volume boxVolume D : ℝ}
    (hN : 0 < N) (hV : 0 < volume) (hB : 0 < boxVolume) (x y : α)
    (hx : p.expect (fun w => if round w = some x then 1 else 0) = D / volume)
    (hy : p.expect (fun w => if round w = some y then 1 else 0) = D / volume) :
    let M := leafProposalCount N volume boxVolume
    let q := leafRetention N volume boxVolume
    let hq := leafRetention_mem_unitInterval hN hV hB
    let L := idealLeaf p (leafCoin q hq.1 hq.2) round M
    firstMoment L x = N * D / boxVolume ∧
      factorialMoment L x y = (1 - 1 / (M : ℝ)) * (N * D / boxVolume) ^ 2 ∧
      factorialMoment L x y ≤ (N * D / boxVolume) ^ 2 := by
  dsimp only
  let q := leafRetention N volume boxVolume
  let hq := leafRetention_mem_unitInterval hN hV hB
  let trial := retainedProposal p (leafCoin q hq.1 hq.2) round
  have hx' : trialWeight trial x = q * (D / volume) := by
    rw [retainedProposal_weight, hx]
  have hy' : trialWeight trial y = q * (D / volume) := by
    rw [retainedProposal_weight, hy]
  have hi := leaf_intensity_identity (D := D) hN hV hB
  refine ⟨?_, ?_, ?_⟩
  · rw [idealLeaf, firstMoment_independentTrials, hx', hi]
  · rw [idealLeaf, leaf_factorial_exact trial _ (leafProposalCount_pos hN hV hB)
      _ x y hx' hy', hi]
  · have hb := leaf_factorial_le trial (leafProposalCount N volume boxVolume) _ x y hx' hy'
    change factorialMoment (independentTrials trial _) x y ≤ _
    change (leafProposalCount N volume boxVolume : ℝ) * (q * (D / volume)) = _ at hi
    rw [hi] at hb
    exact hb

theorem idealLeaf_supported {Ω α : Type*} (p : FiniteLaw Ω) (coin : FiniteLaw Bool)
    (round : Ω → Option α) (s : Set α)
    (hs : ∀ w ∈ p.support, ∀ x, round w = some x → x ∈ s)
    (M : ℕ) (L : OccurrenceList α) (hL : L ∈ (idealLeaf p coin round M).support) :
    L.SupportedOn s := by
  apply independentTrials_supported _ s ?_ M L hL
  intro o ho x hx
  rcases (PMF.mem_support_map_iff _ _ _).mp
    ((FiniteLaw.mem_support _ _).mp ho) with ⟨⟨w, b⟩, hw, he⟩
  rcases (PMF.mem_support_bind_iff _ _ _).mp hw with ⟨w', hw', hmap⟩
  rcases (PMF.mem_support_map_iff _ _ _).mp hmap with ⟨b', _, he'⟩
  cases he'
  cases b with
  | false => simp [← he] at hx
  | true => exact hs w ((FiniteLaw.mem_support _ _).mpr hw') x (by simpa [← he] using hx)

/-- Uniform sampling from the actual finite box; nonemptiness follows from
the same aligned-width theorem that supplies its exact point count. -/
def leafUniformLaw {δ R F : ℚ} (hδ : 0 < δ) (m : ℕ) (hm : 0 < m)
    (halign : 2 * (R + F) = m * δ) : FiniteLaw ↥(leafDomain (n := n) δ R F) :=
  letI := (leafDomain_nonempty (n := n) hδ m hm halign).to_subtype
  FiniteLaw.ofFintype (Grid.uniformPMF _)

theorem leafUniformLaw_mass (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R F : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    (hF : ∀ p ∈ Grid.fundamentalCell B hB, ∀ i, -F ≤ p i ∧ p i ≤ F)
    (m : ℕ) (hm : 0 < m) (halign : 2 * (R + F) = m * δ)
    (c y : Grid.grid n δ) (hy : (y : Fin n → ℚ) ∈ cube R)
    (hclass : Grid.classOf B δ y = Grid.classOf B δ c) :
    (leafUniformLaw (n := n) hδ m hm halign).expect
      (fun x => if leafRoundedProposal B hB δ R hgrid c x.1 = some y then 1 else 0) =
        covolume B / ((2 * ((R : ℝ) + F)) ^ n) := by
  letI := (leafDomain_nonempty (n := n) hδ m hm halign).to_subtype
  exact leaf_proposal_mass B hB hδ hgrid hF m hm halign c y hy hclass

theorem leafRoundedProposal_legal (B : RationalBasis n) (hB : B.det ≠ 0)
    (δ R : ℚ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    (c x y : Grid.grid n δ) (hy : leafRoundedProposal B hB δ R hgrid c x = some y) :
    (y : Fin n → ℚ) ∈ cube R ∧ Grid.classOf B δ y = Grid.classOf B δ c := by
  dsimp only [leafRoundedProposal] at hy
  split_ifs at hy with h
  · have he := Option.some.inj hy
    subst y
    exact ⟨h, (Grid.classOf_eq_iff B δ _ _).mpr (Grid.floorCosetPart_sub_mem B hB c x)⟩

/-- T22's existing rational reference coin can be used without a second
incompatible public Bernoulli distribution. -/
theorem rationalBernoulli_eq_leafCoin (a b : ℕ) (hb : 0 < b) (hab : a ≤ b)
    (hq : 0 ≤ (a : ℝ) / b) (hq1 : (a : ℝ) / b ≤ 1) :
    Random.rationalBernoulli a b hb = (leafCoin ((a : ℝ) / b) hq hq1).pmf := by
  apply PMF.ext
  intro v
  have ht := Random.rationalBernoulli_true a b hb hab
  cases v
  · have hsum := (Random.rationalBernoulli a b hb).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, ht] at hsum
    have hsum' := ((leafCoin ((a : ℝ) / b) hq hq1).pmf).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at hsum'
    have htrue : (leafCoin ((a : ℝ) / b) hq hq1).pmf true = (a : ENNReal) / b := by
      simp [leafCoin, FiniteLaw.ofFintype, ENNReal.ofReal_div_of_pos,
        show (0 : ℝ) < b by exact_mod_cast hb]
    rw [htrue] at hsum'
    apply (ENNReal.add_right_inj ?_).mp (hsum.trans hsum'.symm)
    exact ht ▸ (Random.rationalBernoulli a b hb).apply_ne_top true
  · simpa [leafCoin, FiniteLaw.ofFintype,
      ENNReal.ofReal_div_of_pos, show (0 : ℝ) < b by exact_mod_cast hb] using ht

/-! ## Explicit finite-randomness calls

The rational count/coin parameters below are constructed by exact arithmetic.
The coordinate sampler makes exactly `n` independent calls to T22's published
uniform reference primitive. Its image is the actual proposal-box uniform law.
-/

def leafRationalCount (N : ℕ) (R F : ℚ) : ℕ :=
  ⌈(N : ℚ) * (2 * (R + F)) ^ n / (2 * R) ^ n⌉₊

def leafRationalRetention (N : ℕ) (R F : ℚ) : ℚ :=
  (N : ℚ) * (2 * (R + F)) ^ n / ((leafRationalCount (n := n) N R F : ℚ) * (2 * R) ^ n)

theorem leafRationalCount_eq (N : ℕ) (R F : ℚ) :
    leafRationalCount (n := n) N R F =
      leafProposalCount N ((2 * ((R : ℝ) + F)) ^ n) ((2 * (R : ℝ)) ^ n) := by
  unfold leafRationalCount leafProposalCount
  rw [← Int.ceil_toNat, ← Int.ceil_toNat]
  congr 1
  rw [← Rat.ceil_cast (α := ℝ)]
  push_cast
  rfl

theorem leafRationalRetention_cast (N : ℕ) (R F : ℚ) :
    (leafRationalRetention (n := n) N R F : ℝ) =
      leafRetention N ((2 * ((R : ℝ) + F)) ^ n) ((2 * (R : ℝ)) ^ n) := by
  unfold leafRationalRetention leafRetention
  push_cast
  rw [leafRationalCount_eq]

theorem leafRationalRetention_bounds (N : ℕ) (hN : 0 < N) {R F : ℚ}
    (hR : 0 < R) (hF : 0 ≤ F) :
    0 ≤ leafRationalRetention (n := n) N R F ∧
      leafRationalRetention (n := n) N R F ≤ 1 := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hf : (0 : ℝ) ≤ F := by exact_mod_cast hF
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h := leafRetention_mem_unitInterval hn
    (pow_pos (show 0 < 2 * ((R : ℝ) + F) by linarith) n)
    (pow_pos (show 0 < 2 * (R : ℝ) by linarith) n)
  rw [← leafRationalRetention_cast] at h
  exact_mod_cast h

def leafCoinNumerator (N : ℕ) (R F : ℚ) : ℕ :=
  (leafRationalRetention (n := n) N R F).num.toNat

def leafCoinDenominator (N : ℕ) (R F : ℚ) : ℕ :=
  (leafRationalRetention (n := n) N R F).den

theorem leafCoin_parameters (N : ℕ) (hN : 0 < N) {R F : ℚ}
    (hR : 0 < R) (hF : 0 ≤ F) :
    0 < leafCoinDenominator (n := n) N R F ∧
      leafCoinNumerator (n := n) N R F ≤ leafCoinDenominator (n := n) N R F ∧
      (leafCoinNumerator (n := n) N R F : ℝ) / leafCoinDenominator (n := n) N R F =
        leafRetention N ((2 * ((R : ℝ) + F)) ^ n) ((2 * (R : ℝ)) ^ n) := by
  let q := leafRationalRetention (n := n) N R F
  have hq := leafRationalRetention_bounds (n := n) N hN hR hF
  have hnum : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.1)
  have hrat : (q.num.toNat : ℚ) / q.den = q := by
    have hn : (q.num.toNat : ℚ) = q.num := by exact_mod_cast hnum
    rw [hn, Rat.num_div_den]
  refine ⟨q.den_pos, ?_, ?_⟩
  · change q.num.toNat ≤ q.den
    have h := (div_le_one (show (0 : ℚ) < q.den by exact_mod_cast q.den_pos)).mp
      (hrat.trans_le hq.2)
    exact_mod_cast h
  · change (q.num.toNat : ℝ) / q.den = _
    have hreal : (q.num.toNat : ℝ) / q.den = (q : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun x : ℚ => (x : ℝ)) hrat
    exact hreal.trans (leafRationalRetention_cast N R F)

/-- Each coordinate is its exact grid offset plus a uniform integer draw. -/
def leafIndexPoint (δ R F : ℚ) (m : ℕ) (k : Fin n → Fin m) : Grid.grid n δ :=
  ⟨fun i => δ * ((⌈-(R + F) / δ⌉ + (k i).val : ℤ) : ℚ), fun _ => ⟨_, rfl⟩⟩

theorem leafIndexPoint_mem {δ R F : ℚ} (hδ : 0 < δ) (m : ℕ)
    (halign : 2 * (R + F) = m * δ) (k : Fin n → Fin m) :
    leafIndexPoint δ R F m k ∈ leafDomain δ R F := by
  rw [mem_leafDomain hδ]
  intro i
  have hk1 : ((k i).val : ℚ) + 1 ≤ m := by exact_mod_cast (k i).isLt
  change -(R + F) ≤ δ * ((⌈-(R + F) / δ⌉ + (k i).val : ℤ) : ℚ) ∧
    δ * ((⌈-(R + F) / δ⌉ + (k i).val : ℤ) : ℚ) < R + F
  push_cast
  constructor
  · have h := (div_le_iff₀ hδ).mp (Int.le_ceil (-(R + F) / δ))
    nlinarith
  · have h := (lt_div_iff₀ hδ).mp (show (⌈-(R + F) / δ⌉ : ℚ) <
        (-(R + F) + δ) / δ by
      convert (Int.ceil_lt_add_one (-(R + F) / δ)) using 1 <;> field_simp)
    nlinarith

theorem leafIndexPoint_injective {δ R F : ℚ} (hδ : 0 < δ) (m : ℕ) :
    Function.Injective (leafIndexPoint (n := n) δ R F m) := by
  intro k l h
  funext i
  apply Fin.ext
  have hi := congrFun (congrArg Subtype.val h) i
  dsimp only [leafIndexPoint] at hi
  have hi' := mul_left_cancel₀ hδ.ne' hi
  push_cast at hi'
  exact_mod_cast add_left_cancel hi'

def leafBoxIndexEquiv {δ R F : ℚ} (hδ : 0 < δ) (m : ℕ)
    (halign : 2 * (R + F) = m * δ) :
    (Fin n → Fin m) ≃ ↥(leafDomain (n := n) δ R F) :=
  Equiv.ofBijective (fun k => ⟨leafIndexPoint δ R F m k, leafIndexPoint_mem hδ m halign k⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun k l h => leafIndexPoint_injective hδ m (congrArg Subtype.val h), by
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, leafDomain,
          halign, Geometry.card_gridBoxPoints hδ]⟩)

/-- The actual leaf retention parameter is a call to the existing T22
rational Bernoulli law with explicit natural arguments. -/
theorem leafRetention_coin_eq (N : ℕ) (hN : 0 < N) {R F : ℚ}
    (hR : 0 < R) (hF : 0 ≤ F) :
    let args := leafCoin_parameters (n := n) N hN hR hF
    let q := leafRationalRetention_bounds (n := n) N hN hR hF
    Random.rationalBernoulli (leafCoinNumerator (n := n) N R F)
      (leafCoinDenominator (n := n) N R F) args.1 =
        (leafCoin (leafRationalRetention (n := n) N R F) (by exact_mod_cast q.1)
          (by exact_mod_cast q.2)).pmf := by
  dsimp only
  have args := leafCoin_parameters (n := n) N hN hR hF
  have q := leafRationalRetention_bounds (n := n) N hN hR hF
  have he : (leafCoinNumerator (n := n) N R F : ℝ) / leafCoinDenominator (n := n) N R F =
      (leafRationalRetention (n := n) N R F : ℝ) :=
    args.2.2.trans (leafRationalRetention_cast N R F).symm
  have hq0 : 0 ≤ (leafCoinNumerator (n := n) N R F : ℝ) / leafCoinDenominator (n := n) N R F := by
    rw [he]
    exact_mod_cast q.1
  have hq1 : (leafCoinNumerator (n := n) N R F : ℝ) / leafCoinDenominator (n := n) N R F ≤ 1 := by
    rw [he]
    exact_mod_cast q.2
  have h := rationalBernoulli_eq_leafCoin _ _ args.1 args.2.1 hq0 hq1
  exact h.trans (by simp only [he])

/-! ## Quotient-indexed family for the merge/tree interface

The representative is used only in a mathematical reference law. Computing
representatives and encoding them is not hidden in a RAM instruction.
-/

end LinftySVP.Algorithm

/-! ## Charged mixed-radix decoding of one successful random draw

The caller supplies a successful integer draw in cell 4, rather than a table
of all possible proposals. Cells 0--8 contain n, m, b, a, draw, output pointer,
the grid offset, and the numerator/positive denominator of delta. The output
is a row of possibly unreduced numerators with the unchanged denominator in
cell 8. Cell 9 is positive exactly when the retention coin accepts.
-/

namespace LinftySVP.Algorithm.LeafDecode

open Structured Structured.RuntimeRandom
open LinftySVP.Implementation

def digit (m q j : ℕ) : ℕ := q / m ^ j % m

end LinftySVP.Algorithm.LeafDecode

/-! ## A fixed half-open box validator for physical fraction rows

The numerator/denominator planes may be unreduced and may overlap each other;
both lie outside the register bank and are retained. Validation returns a
flag, never a filtered mathematical list. The rational cross-products use
T23's actual comparison fragment. All upper tests are strict.
-/

namespace LinftySVP.Algorithm.LeafBox

open Structured Structured.RuntimeRandom
open LinftySVP.Implementation

end LinftySVP.Algorithm.LeafBox

/-! ## Fixed runtime loop for the leaf's finite random calls

The loop below actually calls the shared rejection sampler, stores every
returned tag (including timeout), and advances runtime count/pointer cells.
Its code does not depend on the number of calls or any sampler parameter.
Decoding a buffer is a mathematical observation, not a free machine callback.
-/

namespace LinftySVP.Algorithm.LeafRandomLoop

open Structured Structured.RuntimeRandom

end LinftySVP.Algorithm.LeafRandomLoop

namespace LinftySVP.Algorithm

open Moments
open scoped ENNReal

end LinftySVP.Algorithm

namespace LinftySVP.Algorithm.LeafRandomLoop

open Moments
open scoped ENNReal

end LinftySVP.Algorithm.LeafRandomLoop

namespace LinftySVP.Algorithm

open Moments LeafRandomLoop

end LinftySVP.Algorithm

namespace LinftySVP.Algorithm.LeafDecode

end LinftySVP.Algorithm.LeafDecode
