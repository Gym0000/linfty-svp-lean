import LinftySVP.Layered.Proofs.MidpointSmall

/-! Midpoint loss for the actual bounded root draw. -/

noncomputable section
namespace LinftySVP.Layered.Main

open Algorithm Model LossProbability SuperlatticeLoss LossGeometry
open scoped Classical ENNReal

namespace MidpointLoss

private theorem midpoint_large_le (L6 : Literature.BoxPeriodization) (a : Input) (hn : 9 ≤ a.n)
    (d : GridData a.n) (hd : Admissible d) (he : d.ell = chosenScale a.B a.valid)
    (hsub : latticeSubgroup a.B ≤ latticeSubgroup d.gamma.basis)
    (hθ : Analysis.theta d.gamma.basis d.ell ≤ 1 / (2 : ℝ)^h a.n) :
    (Geometry.gridShiftLaw d.gamma.basis hd.2.2.1 d.delta hd.2.1 hd.2.2.2.1).toOuterMeasure
      {c | (Geometry.targetCount d.gamma.basis d.delta d.ell (target a.B a.valid) c : ℝ) <
        (d.ell : ℝ)^a.n / (4 * covolume d.gamma.basis)} ≤ 1/18 := by
  apply measure_le_of_toReal_le _ _ (by norm_num)
  have he' := (chosenScale_spec a.B a.valid).2.2
  rw [← he] at he'
  have hm := Geometry.shortest_target_midpoint_failure L6 a.B d.gamma.basis hd.2.2.1
    hd.2.1 hd.1 hd.2.2.2.1 (ell_grid hd) hsub _ (exists_isShortestInfinity a.B a.valid.1 a.valid.2).choose_spec
    he' hθ
  have hη : (a.n : ℝ) * eta a.n ≤ (1 : ℝ) / 81 := by
    have hn' : (9 : ℝ) ≤ a.n := by exact_mod_cast hn
    have hn₀ : (a.n : ℝ) ≠ 0 := by linarith
    have heq : (a.n : ℝ) * eta a.n = 1 / (a.n : ℝ)^2 := by
      unfold eta
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9) hn' 2])
  have hδ : 1 / (2 : ℝ)^h a.n ≤ 1 / (4096 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (parameter_pow_ge a.n).2
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  refine hm.trans ?_
  have hc : 4 * (a.n : ℝ) * eta a.n ≤ 4 * (1/81 : ℝ) := by linarith
  linarith

private def narrowBad (a : Input) (p : ℕ) (g : Gamma a.n) : Prop :=
  1 / (2 : ℝ)^h a.n <
    Superlattice.GoodEvent.sampledTheta a.B p (MidpointSmall.side a.n (chosenScale a.B a.valid))
      (fun i => (g.u i : ZMod p))

private def rootBudget (n : ℕ) : ℝ≥0∞ := if n ≤ 8 then 1/36 else 1/18
private def drawBudget (n : ℕ) : ℝ≥0∞ := if n ≤ 8 then 1/36 else 0

private theorem loss_budget (n : ℕ) : drawBudget n + rootBudget n = 1/18 := by
  unfold drawBudget rootBudget
  split_ifs
  · have hs := congrArg ENNReal.ofReal (show (1/36 : ℝ) + 1/36 = 1/18 by norm_num)
    simpa only [ENNReal.ofReal_add (by norm_num : 0 ≤ (1/36 : ℝ)) (by norm_num : 0 ≤ (1/36 : ℝ)),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 36),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 18), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] using hs
  · exact zero_add _

private theorem ideal_midpoint_le (L6 : Literature.BoxPeriodization) (a : Input)
    (uni : GridUniform) (d : GridData a.n) (hd : Admissible d)
    (he : d.ell = chosenScale a.B a.valid) {p : ℕ} {g : Gamma a.n}
    (hp : g.p = p) {u : GFH26a.V a.n p} (hu : u = fun i => (g.u i : ZMod p))
    (hlat : latticeSubgroup d.gamma.basis = Superlattice.superlattice a.B p (Superlattice.sampleLift u))
    (hgood : ¬badGamma a.B (chosenScale a.B a.valid) g)
    (hnarrow : a.n ≤ 8 → ¬narrowBad a p g) :
    (idealShift d).toOuterMeasure {z | fewMidpoints d z (target a.B a.valid)} ≤ rootBudget a.n := by
  rw [idealShift_few_midpoints uni d hd]
  by_cases hn : a.n ≤ 8
  · have hrpos : 0 < (MidpointSmall.side a.n d.ell : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by linarith [hd.1] : 0 < d.ell/4)
        (MidpointSmall.side_bounds a.valid.1 hd.1).1)
    have hθ : Analysis.theta d.gamma.basis (MidpointSmall.side a.n d.ell) ≤ 1 / (2 : ℝ)^h a.n := by
      rw [Geometry.sampled_basis_theta L6 a.B _ hd.2.2.1 p u hrpos hlat, hu, he]
      exact le_of_not_gt (hnarrow hn)
    rw [rootBudget, ite_eq_left hn]
    exact MidpointSmall.midpoint_small_le L6 a hn d hd he hθ
  · have hgood' : ¬badGamma a.B d.ell g := by rw [he]; exact hgood
    have hθ := sampled_theta_le L6 hd.2.2.1 hp hu hlat hd.1 hgood'
      (List.mem_cons_self (a := d.ell))
    have hsub : latticeSubgroup a.B ≤ latticeSubgroup d.gamma.basis := by
      rw [hlat]
      exact Superlattice.lattice_le_superlattice _ _ _
    rw [rootBudget, ite_eq_right hn]
    exact midpoint_large_le L6 a (by omega) d hd he hsub hθ

private theorem root_shift_le {n : ℕ} (B : RationalBasis n) (g : Gamma n) (ell : ℚ) (v : Vec n) :
    let d : GridData n := ⟨g,ell,mesh B g.p ell⟩
    (root B g ell).value.toOuterMeasure (okEvent {dz | fewMidpoints dz.1 dz.2 v}) ≤
      (idealShift d).toOuterMeasure {z | fewMidpoints d z v} := by
  let d : GridData n := ⟨g,ell,mesh B g.p ell⟩
  let E : Set (GridData n × Vec n) := {dz | fewMidpoints dz.1 dz.2 v}
  have hset : (fun z => (d,z)) ⁻¹' E = {z | fewMidpoints d z v} := rfl
  have hb := root_event_le B g ell E
  change (root B g ell).value.toOuterMeasure (okEvent E) ≤
    (idealShift d).toOuterMeasure ((fun z => (d,z)) ⁻¹' E) at hb
  rw [hset] at hb
  exact hb

private theorem root_event_empty {n : ℕ} (B : RationalBasis n) (g : Gamma n) (ell : ℚ) (v : Vec n)
    (hz : ¬∃ z, Except.ok (⟨g,ell,mesh B g.p ell⟩,z) ∈ (root B g ell).value.support) :
    (root B g ell).value.toOuterMeasure (okEvent {dz | fewMidpoints dz.1 dz.2 v}) = 0 := by
  apply measure_eq_zero
  rintro (e | ⟨d,z⟩) hs he
  · exact error_not_mem_okEvent he
  · obtain ⟨heq, _⟩ := root_return hs
    subst d
    exact hz ⟨z, hs⟩

private theorem root_bad_le (L6 : Literature.BoxPeriodization) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (geom : GridGeometry red) (uni : GridUniform)
    (ell : ℚ) (hscale : ell = chosenScale a.B a.valid)
    {p : ℕ} (prime : p.Prime) (hp : PrimeAt a ell p)
    {g g' : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hr : Except.ok g' ∈ (preprocess red a.S ell g).value.support)
    (hgood : ¬badGamma a.B (chosenScale a.B a.valid) g)
    (hnarrow : a.n ≤ 8 → ¬narrowBad a p g) :
    (root a.B g' ell).value.toOuterMeasure
      (okEvent {dz | fewMidpoints dz.1 dz.2 (target a.B a.valid)}) ≤ rootBudget a.n := by
  let v := target a.B a.valid
  let D : GridData a.n := ⟨g',ell,mesh a.B g'.p ell⟩
  by_cases hz : ∃ z, Except.ok (D,z) ∈ (root a.B g' ell).value.support
  · obtain ⟨z, hz⟩ := hz
    have he : ell ∈ scaleGrid a.B a.valid.1 := hscale.symm ▸ (chosenScale_spec a.B a.valid).1
    obtain ⟨hell, hd, _, u, _, hu, hlat⟩ := root_sample a red spec geom he prime hp hg hr hz
    have hshift : (root a.B g' ell).value.toOuterMeasure
        (okEvent {dz | fewMidpoints dz.1 dz.2 v}) ≤
          (idealShift D).toOuterMeasure {z | fewMidpoints D z v} := root_shift_le a.B g' ell v
    have hideal : (idealShift D).toOuterMeasure {z | fewMidpoints D z v} ≤ rootBudget a.n :=
      ideal_midpoint_le L6 a uni D hd (hell.trans hscale) (gamma_prime_tag hg) hu hlat hgood hnarrow
    exact hshift.trans hideal
  · have hzero : (root a.B g' ell).value.toOuterMeasure
        (okEvent {dz | fewMidpoints dz.1 dz.2 v}) = 0 := root_event_empty a.B g' ell v hz
    rw [hzero]
    exact zero_le

private theorem pure_no_event {α : Type*} {E : Set α} {a : α} {e : ℝ≥0∞} (ha : a ∉ E) :
    (Comp.pure a).value.toOuterMeasure E ≤ e := by
  simp [PMF.toOuterMeasure_pure_apply, ha]

private theorem empty_root {n : ℕ} {B : RationalBasis n} (v : Vec n) (b : Candidate B)
    (t : Visit n) (e : Stop) (h : t.rooted = none) {ε : ℝ≥0∞} :
    (stopVisit b t e).value.toOuterMeasure (trialEvent B v .midpoint) ≤ ε := by
  apply pure_no_event
  simp [trialEvent, badVisit, h]

private theorem afterRoot_le {n : ℕ} {B : RationalBasis n} (v : Vec n) (best : Candidate B)
    (ell : ℚ) (p : ℕ) (g : Gamma n) (d : GridData n) (z : Vec n)
    (h : ¬(p.Prime ∧ ¬badGamma B ell g ∧ fewMidpoints d z v)) :
    (trialAfterRoot best ⟨ell,none,some p,some g,none,none⟩ d z).value.toOuterMeasure
      (trialEvent B v .midpoint) ≤ 0 := by
  let t : Visit n := ⟨ell,none,some p,some g,some (d,z),none⟩
  have hvisit (b : Candidate B) (s : Option Stop) (ls : Option (List (Vec n) × List (Vec n))) :
      (b, {t with stop := s, trees := ls}) ∉ trialEvent B v .midpoint := by
    simpa [trialEvent, badVisit, t, and_assoc] using h
  unfold trialAfterRoot
  apply answer_bind_le
  · intro e _
    exact pure_no_event (hvisit best (some e) none)
  intro xs _
  apply answer_bind_le
  · intro e _
    exact pure_no_event (hvisit best (some e) none)
  intro ys _
  rw [value_mapC, PMF.toOuterMeasure_map_apply]
  apply le_of_eq
  apply measure_eq_zero
  intro o _
  exact hvisit o.best o.stop (some (xs,ys))

private def rootFailure (a : Input) (ell : ℚ) (p : ℕ) (g : Gamma a.n) :
    Set (Answer (GridData a.n × Vec a.n)) :=
  if p.Prime ∧ ¬badGamma a.B ell g then
    okEvent {dz | fewMidpoints dz.1 dz.2 (target a.B a.valid)}
  else ∅

private theorem mem_rootFailure (a : Input) (ell : ℚ) (p : ℕ) (g : Gamma a.n)
    (d : GridData a.n) (z : Vec a.n) :
    Except.ok (d,z) ∈ rootFailure a ell p g ↔
      p.Prime ∧ ¬badGamma a.B ell g ∧ fewMidpoints d z (target a.B a.valid) := by
  unfold rootFailure
  split_ifs with h
  · simp only [ok_mem_okEvent, Set.mem_ofPred_eq]
    exact ⟨fun hm => ⟨h.1,h.2,hm⟩, fun hm => hm.2.2⟩
  · exact ⟨False.elim, fun hm => h ⟨hm.1,hm.2.1⟩⟩

private theorem rootFailure_le (L6 : Literature.BoxPeriodization) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (geom : GridGeometry red) (uni : GridUniform)
    (ell : ℚ) (he : ell = chosenScale a.B a.valid)
    {p : ℕ} (hp : PrimeAt a ell p)
    {g g' : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hr : Except.ok g' ∈ (preprocess red a.S ell g).value.support)
    (hnarrow : p.Prime → a.n ≤ 8 → ¬narrowBad a p g) :
    (root a.B g' ell).value.toOuterMeasure (rootFailure a ell p g) ≤ rootBudget a.n := by
  unfold rootFailure
  split_ifs with h
  · have hgood : ¬badGamma a.B (chosenScale a.B a.valid) g := he ▸ h.2
    exact root_bad_le L6 a red spec geom uni ell he h.1 hp hg hr hgood (hnarrow h.1)
  · simp

private theorem afterReduction_of_rootFailure_le (a : Input) (ell : ℚ) (p : ℕ)
    (g g' : Gamma a.n) (best : Candidate a.B)
    (hf : (root a.B g' ell).value.toOuterMeasure (rootFailure a ell p g) ≤ rootBudget a.n) :
    (trialAfterReduction best ⟨ell,none,some p,some g,none,none⟩ g').value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .midpoint) ≤ rootBudget a.n := by
  let v := target a.B a.valid
  let t : Visit a.n := ⟨ell,none,some p,some g,none,none⟩
  let E := trialEvent a.B v .midpoint
  have herr (e : Stop) : (stopVisit best t e).value.toOuterMeasure E ≤ 0 :=
    empty_root v best t e rfl
  have hok (d : GridData a.n) (z : Vec a.n) (hz : Except.ok (d,z) ∉ rootFailure a ell p g) :
      (trialAfterRoot best t d z).value.toOuterMeasure E ≤ 0 :=
    afterRoot_le v best ell p g d z (fun ht => hz ((mem_rootFailure a ell p g d z).mpr ht))
  exact reduction_bind_bad_le best t g' ell rfl (rootFailure a ell p g) E
    (rootBudget a.n) hf herr hok

private theorem afterGamma_le (L6 : Literature.BoxPeriodization) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (geom : GridGeometry red) (uni : GridUniform) (best : Candidate a.B)
    {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p)
    {g : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hnarrow : p.Prime → a.n ≤ 8 → ¬narrowBad a p g) :
    (trialAfterGamma red best ⟨chosenScale a.B a.valid,none,some p,some g,none,none⟩ g).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .midpoint) ≤ rootBudget a.n := by
  unfold trialAfterGamma
  apply answer_bind_le
  · intro e _
    exact empty_root _ best _ e rfl
  intro g' hr
  exact afterReduction_of_rootFailure_le a (chosenScale a.B a.valid) p g g' best
    (rootFailure_le L6 a red spec geom uni (chosenScale a.B a.valid) rfl hp hg hr hnarrow)

private theorem afterPrime_le (L6 : Literature.BoxPeriodization) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (geom : GridGeometry red) (uni : GridUniform) (best : Candidate a.B)
    {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p) :
    (trialAfterPrime red best (chosenScale a.B a.valid) p).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .midpoint) ≤ 1/18 := by
  let E := trialEvent a.B (target a.B a.valid) .midpoint
  let D : Set (Answer (Gamma a.n)) :=
    {o | p.Prime ∧ a.n ≤ 8 ∧ o ∈ okEvent {g | narrowBad a p g}}
  have hD : (gamma a.B p).value.toOuterMeasure D ≤ drawBudget a.n := by
    by_cases h : p.Prime ∧ a.n ≤ 8
    · rw [drawBudget, ite_eq_left h.2]
      exact ((gamma a.B p).value.toOuterMeasure.mono (show D ⊆ _ from fun _ ho => ho.2.2)).trans
        (MidpointSmall.gamma_side_bad_le L6 a h.1 hp h.2)
    · have he : D = ∅ := by
        ext o
        constructor
        · exact fun ho => (h ⟨ho.1,ho.2.1⟩).elim
        · simp
      simp [he]
  unfold trialAfterPrime
  refine (measure_le_add_of_comp_bind _ _ D E (drawBudget a.n) (rootBudget a.n) hD ?_).trans
    (loss_budget a.n).le
  intro ans hg hsafe
  cases ans with
  | error e => exact empty_root _ best _ e rfl
  | ok g =>
    exact afterGamma_le L6 a red spec geom uni best hp hg
      (fun hprime hn hbad => hsafe ⟨hprime, hn, ok_mem_okEvent.mpr hbad⟩)

private theorem trial_bad_le (L6 : Literature.BoxPeriodization) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (geom : GridGeometry red) (uni : GridUniform) (best : Candidate a.B) :
    (trial red (chosenScale a.B a.valid) best).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .midpoint) ≤ 1/18 := by
  rw [trial_steps]
  apply answer_bind_le
  · intro e _
    exact empty_root _ best _ e rfl
  intro p hp
  exact afterPrime_le L6 a red spec geom uni best hp

end MidpointLoss

variable (image : Image)

theorem midpointLoss_holds : Literature.BoxPeriodization → ForReductions fun r =>
    GridGeometry r → GridUniform → LossAt r .midpoint image.cutoff.value := by
  intro L6 red spec geom uni a _
  apply basic_bad_le a.valid red .midpoint (1/18)
  exact MidpointLoss.trial_bad_le L6 a red spec geom uni

end LinftySVP.Layered.Main
