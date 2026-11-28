import LinftySVP.Layered.Proofs.ExtractionLoss

/-!
# Per-target extraction failure bound

Generalizes `ExtractionMoments.ideal_missed_le` and `ExtractionLoss` from the
selected `target a.B a.valid` to any fixed shortest vector `v`
(`IsShortestInfinity a.B v`).
-/

noncomputable section

namespace LinftySVP.Layered.Enumeration

open Algorithm
open LinftySVP.Layered.Main
open LinftySVP.Layered.Main.Model
open LinftySVP.Layered.Main.LossProbability
open LinftySVP.Layered.Main.LossGeometry
open LinftySVP.Layered.Main.SuperlatticeLoss
open LinftySVP.Layered.Main.ExtractionMoments
open Moments
open scoped Classical ENNReal BigOperators

namespace TargetExtractionLoss

open private allowed allowed_iff intensity intensity_pos ideal_momentBounds
  success_constant law_probability
  from LinftySVP.Layered.Proofs.ExtractionMoments
open private compare_successful_bind stopped_zero root_without_extraction
  termination_le
  from LinftySVP.Layered.Proofs.ExtractionLoss

theorem ideal_missed_leFor (a : Input) {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (d : GridData a.n) (hd : Admissible d)
    (z : Main.Vec a.n) (hz : z ∈ Grid.grid a.n d.delta) (he : d.ell = chosenScale a.B a.valid)
    (hsub : latticeSubgroup a.B ≤ latticeSubgroup d.gamma.basis)
    (hθ : ∀ j < treeDepth a.n, Analysis.theta d.gamma.basis (radiusAt d j) ≤ 1 / (2 : ℝ) ^ h a.n)
    (hD : (d.ell : ℝ) ^ a.n / (4 * (9 / 8 : ℝ) ^ a.n * 2 ^ (4 * h a.n)) ≤ covolume d.gamma.basis)
    (ht : TreeMoments) (hj : ¬fewMidpoints d z v) :
    (pairLaw (idealBuild d (treeDepth a.n) z)).toOuterMeasure
      {ls | missedPair d.ell v ls.1 ls.2} ≤ 1 / 18 := by
  let k := treeDepth a.n
  let B := d.gamma.basis
  let v' : Grid.grid a.n d.delta := ⟨v, hd.2.2.2.1 (hsub hv.1)⟩
  let c := quotientOf d z
  let S := Geometry.targetPairs B d.delta d.ell v' c
  let left := fun p : Grid.grid a.n d.delta × Grid.grid a.n d.delta => p.1.val
  let right := fun p : Grid.grid a.n d.delta × Grid.grid a.n d.delta => p.2.val
  let A := intensity d k
  let P := law d k z
  let L := P.map OccurrenceList.ofList
  have hscale := (chosenScale_spec a.B a.valid).2.2
  rw [← he] at hscale
  have hshape (p) (hp : p ∈ S) :=
    Geometry.shortest_targetPairs_supported hd.2.1 hd.1 B v' hv hscale c hp
  have hcoset (p) (hp : p ∈ S) :=
    Geometry.targetPairs_coset B d.delta d.ell v' (hsub hv.1) c hp
  have hR : radiusAt d k = rationalWidth a.n d.ell 0 := by rw [radiusAt, Nat.sub_self]
  have hc : c = Grid.classOf B d.delta ⟨z, hz⟩ := by
    unfold c quotientOf
    exact dite_eq_left hz
  have hleft : ∀ p ∈ S, left p ∈ allowed d k z := by
    intro p hp
    apply (allowed_iff hd hz).mpr
    refine ⟨hR.symm ▸ (hshape p hp).1, ?_⟩
    have h := (hcoset p hp).1
    rw [hc, Grid.classOf_eq_iff] at h
    exact h
  have hright : ∀ p ∈ S, right p ∈ allowed d k z := by
    intro p hp
    apply (allowed_iff hd hz).mpr
    refine ⟨hR.symm ▸ (hshape p hp).2.1, ?_⟩
    have h := (hcoset p hp).2
    rw [hc, Grid.classOf_eq_iff] at h
    exact h
  have hrel : Target.OneToOne S left right :=
    ⟨fun x hx y hy h => Geometry.targetPairs_fst_injective _ _ _ _ _ hx hy (Subtype.ext h),
     fun x hx y hy h => Geometry.targetPairs_snd_injective _ _ _ _ _ hx hy (Subtype.ext h)⟩
  have hJ : (d.ell : ℝ) ^ a.n / (4 * covolume B) ≤ (S.card : ℝ) := by
    rw [Geometry.targetPairs_card]
    exact le_of_not_gt ((not_congr (few_midpoints_iff d z v hz)).mp hj)
  have hJpos : 0 < S.card := by
    have h₀ : 0 < (d.ell : ℝ) ^ a.n / (4 * covolume B) :=
      div_pos (pow_pos (by exact_mod_cast hd.1) _) (by positivity [covolume_pos hd.2.2.1])
    exact_mod_cast h₀.trans_le hJ
  have hA : 0 < A := intensity_pos hd k
  have hMass : targetMassLower a.n ≤ Target.mass A S.card := by
    have h₁ := targetMassLower_le_mass (by exact_mod_cast hd.1) hD
    refine le_trans h₁ (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hJ (sq_nonneg A)))
    unfold A intensity
    rw [hR, rationalWidth_eq]
    have hR₀ := (width_pos a.n 0 (show (0 : ℝ) < d.ell by exact_mod_cast hd.1)).ne'
    dsimp [B]
    field_simp [hR₀, (covolume_pos hd.2.2.1).ne']
    ring
  have hM := ideal_momentBounds d hd hz (ht a.n d a.valid.1 hd k le_rfl z hz)
    (Real.one_le_exp (epsilonBudget_nonneg a.n)) (factorAt_bound d hθ)
  have hb := Target.oneToOne_exponential_extraction hM hM S left right hrel hleft hright hA hJpos
  have hsuccess : (17 / 18 : ℝ) ≤ Target.probability (L.prod L)
      (fun ls => 0 < Target.relationMass S left right ls.1 ls.2) :=
    (success_constant a.n a.valid.1).trans <| by
      simpa only [targetSuccessLower, one_div] using
        (Target.extraction_bound_mono (ε := epsilonBudget a.n) (targetMassLower_pos a.n) hMass).trans hb
  have hhit (ls : OccurrenceList (Main.Vec a.n) × OccurrenceList (Main.Vec a.n))
      (hls : 0 < Target.relationMass S left right ls.1 ls.2) :
      ¬missedPair d.ell v ls.1.toList ls.2.toList := by
    obtain ⟨p, hp, i, j, hi, hj⟩ :=
      (Target.relationMass_pos_iff S left right ls.1 ls.2).mp hls
    intro hmiss
    apply hmiss
    refine ⟨ls.1.value i, List.mem_ofFn.mpr ⟨i, rfl⟩,
      ls.2.value j, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_, ?_⟩
    · rw [hi, hj]
      exact congrArg Subtype.val (Geometry.targetPairs_difference B d.delta d.ell v' c hp)
    · rw [hi, hj]
      exact (hshape p hp).2.2
  apply measure_le_of_toReal_le _ _ (by norm_num)
  change ((P.prod P).pmf.toOuterMeasure {ls | missedPair d.ell v ls.1 ls.2}).toReal ≤ _
  rw [law_probability]
  have heq : Target.probability (L.prod L)
      (fun ls => missedPair d.ell v ls.1.toList ls.2.toList) =
      Target.probability (P.prod P) (fun ls => missedPair d.ell v ls.1 ls.2) := by
    simp only [Target.probability, FiniteLaw.expect_prod, L, FiniteLaw.expect_map,
      Function.comp_def, OccurrenceList.toList_ofList]
  rw [← heq]
  refine (Target.probability_mono _ (fun ls _ hmiss hp => hhit ls hp hmiss)).trans ?_
  rw [Target.probability_compl, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  linarith

private theorem actual_missed_leFor (a : Input) (v : Main.Vec a.n)
    (d : GridData a.n) (hd : Admissible d) (z : Main.Vec a.n)
    (hz : z ∈ Grid.grid a.n d.delta) (tc : TreeComparison)
    (best : Candidate a.B) (ell : ℚ) (p : ℕ) (g : Gamma a.n) (he : d.ell = ell) :
    (trialAfterRoot best ⟨ell, none, some p, some g, none, none⟩ d z).value.toOuterMeasure
      (trialEvent a.B v .extraction) ≤
      (pairLaw (idealBuild d (treeDepth a.n) z)).toOuterMeasure
        {ls | missedPair d.ell v ls.1 ls.2} := by
  let q := idealBuild d (treeDepth a.n) z
  let P := build a.S d (treeDepth a.n) z
  let E := trialEvent a.B v .extraction
  let F : Set (List (Main.Vec a.n) × List (Main.Vec a.n)) :=
    {ls | missedPair d.ell v ls.1 ls.2}
  have hc : ∀ xs, P.value (.ok xs) ≤ q xs := tc a d hd _ le_rfl z hz
  unfold trialAfterRoot pairLaw
  apply compare_successful_bind P q _ (fun xs => q.map (Prod.mk xs)) E F hc
  · intro e
    exact stopped_zero _ best _ e
  intro xs
  rw [show q.map (Prod.mk xs) = q.bind (fun ys => PMF.pure (xs, ys)) by rfl]
  apply compare_successful_bind P q _ (fun ys => PMF.pure (xs, ys)) E F hc
  · intro e
    exact stopped_zero _ best _ e
  intro ys
  exact termination_le _ best ell p g d z xs ys he

private theorem at_root_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red)
    (tm : TreeMoments) (tc : TreeComparison)
    (best : Candidate a.B) (ell : ℚ) (hscale : ell = chosenScale a.B a.valid)
    {p : ℕ} (hp : PrimeAt a ell p)
    {g g' : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hr : Except.ok g' ∈ (preprocess red a.S ell g).value.support)
    (d : GridData a.n) (z : Main.Vec a.n)
    (hroot : Except.ok (d, z) ∈ (root a.B g' ell).value.support) :
    (trialAfterRoot best ⟨ell, none, some p, some g, none, none⟩ d z).value.toOuterMeasure
      (trialEvent a.B v .extraction) ≤ 1 / 18 := by
  by_cases h : p.Prime ∧ ¬badGamma a.B ell g ∧ ¬fewMidpoints d z v
  · have he : ell ∈ scaleGrid a.B a.valid.1 := hscale.symm ▸ (chosenScale_spec a.B a.valid).1
    obtain ⟨hell, hd, hz, u, hune, hu, hrep⟩ := root_sample a red spec geom he h.1 hp hg hr hroot
    have hsub : latticeSubgroup a.B ≤ latticeSubgroup d.gamma.basis := by
      rw [hrep]
      exact Superlattice.lattice_le_superlattice _ _ _
    have hθ (j : ℕ) (hj : j < treeDepth a.n) :
        Analysis.theta d.gamma.basis (radiusAt d j) ≤ 1 / (2 : ℝ) ^ Algorithm.h a.n := by
      have hradius : radiusAt d j ∈ ell :: widths a.n ell := by
        apply List.mem_cons_of_mem
        unfold radiusAt
        rw [hell]
        exact List.mem_map.mpr ⟨treeDepth a.n - j,
          List.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)), rfl⟩
      have hellpos : 0 < ell := by rw [← hell]; exact hd.1
      exact sampled_theta_le L6 hd.2.2.1 (gamma_prime_tag hg) hu hrep hellpos h.2.1 hradius
    let : Fact p.Prime := ⟨h.1⟩
    have hpUpper : (p : ℝ) ≤ 4 * (primeTarget a.B d.ell : ℝ) := by
      rw [hell, hscale]
      exact prime_at_upper a (hscale ▸ hp)
    have hD := Geometry.sampled_basis_covolume_lower (p := p) a.B d.gamma.basis a.valid.2 hd.2.2.1
      u hune hrep hd.1 hpUpper
    exact (actual_missed_leFor a v d hd z hz tc best ell p g hell).trans
      (ideal_missed_leFor a hv d hd z hz (hell.trans hscale) hsub hθ hD tm h.2.2)
  · exact (root_without_extraction v best ell p g d z h).trans zero_le

private theorem afterReduction_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red)
    (tm : TreeMoments) (tc : TreeComparison)
    (best : Candidate a.B) (ell : ℚ) (hscale : ell = chosenScale a.B a.valid)
    {p : ℕ} (hp : PrimeAt a ell p)
    {g g' : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hr : Except.ok g' ∈ (preprocess red a.S ell g).value.support) :
    (trialAfterReduction best ⟨ell, none, some p, some g, none, none⟩ g').value.toOuterMeasure
      (trialEvent a.B v .extraction) ≤ 1 / 18 := by
  let t : Visit a.n := ⟨ell, none, some p, some g, none, none⟩
  let E := trialEvent a.B v .extraction
  have herr (e : Stop) : (stopVisit best t e).value.toOuterMeasure E ≤ 1 / 18 :=
    (stopped_zero v best t e).le.trans zero_le
  have hok (d : GridData a.n) (z : Main.Vec a.n)
      (hroot : Except.ok (d, z) ∈ (root a.B g' ell).value.support) :
      (trialAfterRoot best t d z).value.toOuterMeasure E ≤ 1 / 18 :=
    at_root_leFor L6 a hv red spec geom tm tc best ell hscale hp hg hr d z hroot
  exact reduction_bind_le best t g' ell rfl E (1 / 18) herr hok

private theorem afterGamma_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red)
    (tm : TreeMoments) (tc : TreeComparison)
    (best : Candidate a.B) {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p)
    {g : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support) :
    (trialAfterGamma red best ⟨chosenScale a.B a.valid, none, some p, some g, none, none⟩ g).value.toOuterMeasure
      (trialEvent a.B v .extraction) ≤ 1 / 18 := by
  unfold trialAfterGamma
  apply answer_bind_le
  · intro e _
    exact (stopped_zero _ best _ e).le.trans zero_le
  intro g' hr
  exact afterReduction_leFor L6 a hv red spec geom tm tc best (chosenScale a.B a.valid) rfl hp hg hr

private theorem afterPrime_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red)
    (tm : TreeMoments) (tc : TreeComparison)
    (best : Candidate a.B) {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p) :
    (trialAfterPrime red best (chosenScale a.B a.valid) p).value.toOuterMeasure
      (trialEvent a.B v .extraction) ≤ 1 / 18 := by
  unfold trialAfterPrime
  apply answer_bind_le
  · intro e _
    exact (stopped_zero _ best _ e).le.trans zero_le
  intro g hg
  exact afterGamma_leFor L6 a hv red spec geom tm tc best hp hg

theorem trial_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red)
    (tm : TreeMoments) (tc : TreeComparison) (best : Candidate a.B) :
    (trial red (chosenScale a.B a.valid) best).value.toOuterMeasure
      (trialEvent a.B v .extraction) ≤ 1 / 18 := by
  rw [trial_steps]
  apply answer_bind_le
  · intro e _
    exact (stopped_zero _ best _ e).le.trans zero_le
  intro p hp
  exact afterPrime_leFor L6 a hv red spec geom tm tc best hp

end TargetExtractionLoss
end LinftySVP.Layered.Enumeration
