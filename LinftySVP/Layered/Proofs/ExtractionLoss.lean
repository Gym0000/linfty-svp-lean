import LinftySVP.Layered.Proofs.ExtractionMoments

/-! The complete-tree portion of the counted law is dominated by the ideal
pair law at that very root. Interrupted trees have no extraction event. -/

noncomputable section
namespace LinftySVP.Layered.Main

open Algorithm Model LossProbability LossGeometry SuperlatticeLoss ExtractionMoments
open scoped Classical ENNReal

namespace ExtractionLoss

private theorem ok_map_apply {α : Type} (p : PMF α) (x : α) :
    (p.map (@Except.ok Stop α)) (.ok x) = p x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    simp [Ne.symm hy]

private theorem compare_successful_bind {α β γ : Type}
    (c : Comp (Answer α)) (q : PMF α) (f : Answer α → Comp β) (g : α → PMF γ)
    (E : Set β) (F : Set γ)
    (hc : ∀ a, c.value (.ok a) ≤ q a)
    (herr : ∀ e, (f (.error e)).value.toOuterMeasure E = 0)
    (hok : ∀ a, (f (.ok a)).value.toOuterMeasure E ≤ (g a).toOuterMeasure F) :
    (c.bind f).value.toOuterMeasure E ≤ (q.bind g).toOuterMeasure F := by
  let G : Answer α → PMF γ := fun
    | .error _ => q.bind g
    | .ok a => g a
  have hg : (q.map (@Except.ok Stop α)).bind G = q.bind g := by
    rw [PMF.bind_map]
    rfl
  rw [Comp.value_bind, ← hg, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  apply ENNReal.tsum_le_tsum
  rintro (e | a)
  · rw [herr, mul_zero]
    exact zero_le
  · rw [ok_map_apply]
    exact mul_le_mul' (hc a) (hok a)

private theorem stopped_zero {n : ℕ} {B : RationalBasis n} (v : Vec n) (b : Candidate B)
    (t : Visit n) (e : Stop) :
    (stopVisit b t e).value.toOuterMeasure (trialEvent B v .extraction) = 0 := by
  simp [stopVisit, PMF.toOuterMeasure_pure_apply, trialEvent, badVisit]

private theorem root_without_extraction {n : ℕ} {B : RationalBasis n}
    (v : Vec n) (b : Candidate B) (ell : ℚ) (p : ℕ) (g : Gamma n)
    (d : GridData n) (z : Vec n)
    (h : ¬(p.Prime ∧ ¬badGamma B ell g ∧ ¬fewMidpoints d z v)) :
    (trialAfterRoot b ⟨ell,none,some p,some g,none,none⟩ d z).value.toOuterMeasure
      (trialEvent B v .extraction) ≤ 0 := by
  unfold trialAfterRoot
  apply answer_bind_le
  · intro e _
    exact (stopped_zero v b _ e).le
  intro xs _
  apply answer_bind_le
  · intro e _
    exact (stopped_zero v b _ e).le
  intro ys _
  rw [value_mapC, PMF.toOuterMeasure_map_apply]
  apply le_of_eq
  apply measure_eq_zero
  intro o _
  let t : Visit n := ⟨ell,o.stop,some p,some g,some (d,z),some (xs,ys)⟩
  change (o.best,t) ∉ trialEvent B v .extraction
  intro ho
  obtain ⟨hp, _, hg, hj, _⟩ := ho
  exact h ⟨hp p rfl, hg g rfl, hj (d,z) rfl⟩

private theorem termination_le {n : ℕ} {B : RationalBasis n} (v : Vec n) (b : Candidate B)
    (ell : ℚ) (p : ℕ) (g : Gamma n) (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (he : d.ell = ell) :
    (mapC (fun (out : SearchResult B) =>
      (out.best, (⟨ell,out.stop,some p,some g,some (d,z),some (xs,ys)⟩ : Visit n)))
      (terminal d z xs ys b)).value.toOuterMeasure (trialEvent B v .extraction) ≤
      (PMF.pure (xs,ys)).toOuterMeasure {ls | missedPair d.ell v ls.1 ls.2} := by
  by_cases hm : missedPair d.ell v xs ys
  · rw [PMF.toOuterMeasure_pure_apply, ite_eq_left (show (xs,ys) ∈ _ from hm)]
    exact measure_le_one _ _
  · rw [value_mapC, PMF.toOuterMeasure_map_apply]
    apply le_trans (b := 0) _ (zero_le)
    apply le_of_eq
    apply measure_eq_zero
    intro o _
    let t : Visit n := ⟨ell,o.stop,some p,some g,some (d,z),some (xs,ys)⟩
    change (o.best,t) ∉ trialEvent B v .extraction
    intro ho
    obtain ⟨_, _, _, _, ls, hl, hs⟩ := ho
    have hl' := Option.some.inj hl
    change missedPair ell v ls.1 ls.2 at hs
    rw [← hl'] at hs
    exact hm (by simpa only [he] using hs)

private theorem actual_missed_le (a : Input) (d : GridData a.n) (hd : Admissible d) (z : Vec a.n)
    (hz : z ∈ Grid.grid a.n d.delta) (tc : TreeComparison)
    (best : Candidate a.B) (ell : ℚ) (p : ℕ) (g : Gamma a.n) (he : d.ell = ell) :
    (trialAfterRoot best ⟨ell,none,some p,some g,none,none⟩ d z).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .extraction) ≤
      (pairLaw (idealBuild d (treeDepth a.n) z)).toOuterMeasure
        {ls | missedPair d.ell (target a.B a.valid) ls.1 ls.2} := by
  let q := idealBuild d (treeDepth a.n) z
  let P := build a.S d (treeDepth a.n) z
  let E := trialEvent a.B (target a.B a.valid) .extraction
  let F : Set (List (Vec a.n) × List (Vec a.n)) :=
    {ls | missedPair d.ell (target a.B a.valid) ls.1 ls.2}
  have hc : ∀ xs, P.value (.ok xs) ≤ q xs := tc a d hd _ le_rfl z hz
  unfold trialAfterRoot pairLaw
  apply compare_successful_bind P q _ (fun xs => q.map (Prod.mk xs)) E F hc
  · intro e
    exact stopped_zero _ best _ e
  intro xs
  rw [show q.map (Prod.mk xs) = q.bind (fun ys => PMF.pure (xs,ys)) by rfl]
  apply compare_successful_bind P q _ (fun ys => PMF.pure (xs,ys)) E F hc
  · intro e
    exact stopped_zero _ best _ e
  intro ys
  exact termination_le _ best ell p g d z xs ys he

private theorem at_root_le (L6 : Literature.BoxPeriodization) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (geom : GridGeometry red) (tm : TreeMoments) (tc : TreeComparison)
    (best : Candidate a.B) (ell : ℚ) (hscale : ell = chosenScale a.B a.valid)
    {p : ℕ} (hp : PrimeAt a ell p)
    {g g' : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hr : Except.ok g' ∈ (preprocess red a.S ell g).value.support)
    (d : GridData a.n) (z : Vec a.n)
    (hroot : Except.ok (d,z) ∈ (root a.B g' ell).value.support) :
    (trialAfterRoot best ⟨ell,none,some p,some g,none,none⟩ d z).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .extraction) ≤ 1/18 := by
  let v := target a.B a.valid
  by_cases h : p.Prime ∧ ¬badGamma a.B ell g ∧ ¬fewMidpoints d z v
  · have he : ell ∈ scaleGrid a.B a.valid.1 := hscale.symm ▸ (chosenScale_spec a.B a.valid).1
    obtain ⟨hell, hd, hz, u, hune, hu, hrep⟩ := root_sample a red spec geom he h.1 hp hg hr hroot
    have hsub : latticeSubgroup a.B ≤ latticeSubgroup d.gamma.basis := by
      rw [hrep]
      exact Superlattice.lattice_le_superlattice _ _ _
    have hθ (j : ℕ) (hj : j < treeDepth a.n) :
        Analysis.theta d.gamma.basis (radiusAt d j) ≤ 1/(2 : ℝ)^Algorithm.h a.n := by
      have hradius : radiusAt d j ∈ ell :: widths a.n ell := by
        apply List.mem_cons_of_mem
        unfold radiusAt
        rw [hell]
        exact List.mem_map.mpr ⟨treeDepth a.n - j, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)), rfl⟩
      have hellpos : 0 < ell := by rw [← hell]; exact hd.1
      exact sampled_theta_le L6 hd.2.2.1 (gamma_prime_tag hg) hu hrep hellpos h.2.1 hradius
    let : Fact p.Prime := ⟨h.1⟩
    have hpUpper : (p : ℝ) ≤ 4 * (primeTarget a.B d.ell : ℝ) := by
      rw [hell, hscale]
      exact prime_at_upper a (hscale ▸ hp)
    have hD := Geometry.sampled_basis_covolume_lower (p := p) a.B d.gamma.basis a.valid.2 hd.2.2.1
      u hune hrep hd.1 hpUpper
    exact (actual_missed_le a d hd z hz tc best ell p g hell).trans
      (ideal_missed_le a d hd z hz (hell.trans hscale) hsub hθ hD tm h.2.2)
  · exact (root_without_extraction v best ell p g d z h).trans (zero_le)

private theorem afterReduction_le (L6 : Literature.BoxPeriodization) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (geom : GridGeometry red) (tm : TreeMoments) (tc : TreeComparison)
    (best : Candidate a.B) (ell : ℚ) (hscale : ell = chosenScale a.B a.valid)
    {p : ℕ} (hp : PrimeAt a ell p)
    {g g' : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hr : Except.ok g' ∈ (preprocess red a.S ell g).value.support) :
    (trialAfterReduction best ⟨ell,none,some p,some g,none,none⟩ g').value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .extraction) ≤ 1/18 := by
  let v := target a.B a.valid
  let t : Visit a.n := ⟨ell,none,some p,some g,none,none⟩
  let E := trialEvent a.B v .extraction
  have herr (e : Stop) : (stopVisit best t e).value.toOuterMeasure E ≤ 1/18 :=
    (stopped_zero v best t e).le.trans zero_le
  have hok (d : GridData a.n) (z : Vec a.n)
      (hroot : Except.ok (d,z) ∈ (root a.B g' ell).value.support) :
      (trialAfterRoot best t d z).value.toOuterMeasure E ≤ 1/18 :=
    at_root_le L6 a red spec geom tm tc best ell hscale hp hg hr d z hroot
  exact reduction_bind_le best t g' ell rfl E (1/18) herr hok

private theorem afterGamma_le (L6 : Literature.BoxPeriodization) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (geom : GridGeometry red) (tm : TreeMoments) (tc : TreeComparison)
    (best : Candidate a.B) {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p)
    {g : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support) :
    (trialAfterGamma red best ⟨chosenScale a.B a.valid,none,some p,some g,none,none⟩ g).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .extraction) ≤ 1/18 := by
  unfold trialAfterGamma
  apply answer_bind_le
  · intro e _
    exact (stopped_zero _ best _ e).le.trans (zero_le)
  intro g' hr
  exact afterReduction_le L6 a red spec geom tm tc best (chosenScale a.B a.valid) rfl hp hg hr

private theorem afterPrime_le (L6 : Literature.BoxPeriodization) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (geom : GridGeometry red) (tm : TreeMoments) (tc : TreeComparison)
    (best : Candidate a.B) {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p) :
    (trialAfterPrime red best (chosenScale a.B a.valid) p).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .extraction) ≤ 1/18 := by
  unfold trialAfterPrime
  apply answer_bind_le
  · intro e _
    exact (stopped_zero _ best _ e).le.trans (zero_le)
  intro g hg
  exact afterGamma_le L6 a red spec geom tm tc best hp hg

private theorem trial_le (L6 : Literature.BoxPeriodization) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (geom : GridGeometry red) (tm : TreeMoments) (tc : TreeComparison)
    (best : Candidate a.B) :
    (trial red (chosenScale a.B a.valid) best).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .extraction) ≤ 1/18 := by
  rw [trial_steps]
  apply answer_bind_le
  · intro e _
    exact (stopped_zero _ best _ e).le.trans (zero_le)
  intro p hp
  exact afterPrime_le L6 a red spec geom tm tc best hp

end ExtractionLoss

variable (image : Image)

theorem extractionLoss_holds : Literature.BoxPeriodization → ForReductions fun r =>
    GridGeometry r → TreeMoments → TreeComparison → LossAt r .extraction image.cutoff.value := by
  intro L6 red spec geom tm tc a _
  apply basic_bad_le a.valid red .extraction (1/18)
  exact ExtractionLoss.trial_le L6 a red spec geom tm tc

end LinftySVP.Layered.Main
