import LinftySVP.Layered.Proofs.MidpointLoss

/-!
# Per-target midpoint failure bound

Generalizes `MidpointSmall` and `MidpointLoss` from the noncomputably chosen
`target a.B a.valid` to an arbitrary shortest vector `v` (`IsShortestInfinity a.B v`),
uniformly over all dimensions (`1 ≤ a.n ≤ 8` and `9 ≤ a.n`).
-/

noncomputable section

namespace LinftySVP.Layered.Enumeration

open Algorithm
open LinftySVP.Layered.Main
open LinftySVP.Layered.Main.Model
open LinftySVP.Layered.Main.LossProbability
open LinftySVP.Layered.Main.SuperlatticeLoss
open LinftySVP.Layered.Main.LossGeometry
open _root_.LinftySVP.Geometry
open scoped Classical ENNReal BigOperators

namespace TargetMidpointLoss

open MidpointSmall (slack side side_bounds gamma_side_bad_le)
open private cornerLower cornerCount_sum_le corner_volume box_loss_le
  from LinftySVP.Layered.Proofs.MidpointSmall
open private narrowBad rootBudget drawBudget loss_budget root_shift_le
  root_event_empty empty_root afterRoot_le
  from LinftySVP.Layered.Proofs.MidpointLoss

private theorem target_coordFor (a : Input) {v : Main.Vec a.n}
    (hv : IsShortestInfinity a.B v) (i : Fin a.n) :
    |v i| ≤ (1 + slack a.n) * chosenScale a.B a.valid := by
  by_cases hn : a.n = 1
  · obtain ⟨n, B, hb⟩ := a
    dsimp only at hn v hv i ⊢
    subst n
    have hc := abs_coord_le_infNorm v i
    rw [hv.infNorm_eq_shortestLength, ← chosenScale_one B hb] at hc
    simpa [slack] using (show |v i| ≤ chosenScale B hb by exact_mod_cast hc)
  · rw [slack, ite_eq_right hn]
    exact shortest_target_coordinate_bound hv (chosenScale_spec a.B a.valid).2.2 i

theorem midpoint_small_leFor (L6 : Literature.BoxPeriodization) (a : Input) (hn : a.n ≤ 8)
    {v : Main.Vec a.n} (hv_short : IsShortestInfinity a.B v)
    (d : GridData a.n) (hd : Admissible d) (he : d.ell = chosenScale a.B a.valid)
    (hθ : Analysis.theta d.gamma.basis (side a.n d.ell) ≤ 1 / (2 : ℝ) ^ h a.n) :
    (gridShiftLaw d.gamma.basis hd.2.2.1 d.delta hd.2.1 hd.2.2.2.1).toOuterMeasure
      {c | (targetCount d.gamma.basis d.delta d.ell v c : ℝ) <
        (d.ell : ℝ) ^ a.n / (4 * covolume d.gamma.basis)} ≤ 1 / 36 := by
  let w := side a.n d.ell
  let M := (w : ℝ) ^ a.n / covolume d.gamma.basis
  let center := fun (b : Fin a.n → Bool) i => 2 * cornerLower d.ell w v b i + w
  let A := fun b => {c | (boxCount d.gamma.basis d.delta (center b) w c : ℝ) < M / 2}
  let μ := gridShiftLaw d.gamma.basis hd.2.2.1 d.delta hd.2.1 hd.2.2.2.1
  have hv : ∀ i, |v i| ≤ (1 + slack a.n) * d.ell := fun i => he ▸ target_coordFor a hv_short i
  have hsub : {c | (targetCount d.gamma.basis d.delta d.ell v c : ℝ) <
      (d.ell : ℝ) ^ a.n / (4 * covolume d.gamma.basis)} ⊆ ⋃ b, A b := by
    intro c hc
    by_contra h
    have hl (b : Fin a.n → Bool) : M / 2 ≤ (boxCount d.gamma.basis d.delta (center b) w c : ℝ) :=
      le_of_not_gt (fun hb => h (Set.mem_iUnion.mpr ⟨b, hb⟩))
    have hsum := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hl b)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at hsum
    have hj : (∑ b : Fin a.n → Bool, (boxCount d.gamma.basis d.delta (center b) w c : ℝ)) ≤
        targetCount d.gamma.basis d.delta d.ell v c := by
      exact_mod_cast cornerCount_sum_le hd.2.1 hd.1 a.valid.1 v hv d.gamma.basis c
    have hvol := div_le_div_of_nonneg_right (corner_volume a.valid.1 hd.1)
      (covolume_pos hd.2.2.1).le
    have hv' : (3 / 4 : ℝ) * ((d.ell : ℝ) ^ a.n / covolume d.gamma.basis) ≤ (2 : ℝ) ^ a.n * M := by
      unfold M w
      simpa only [mul_div_assoc] using hvol
    have hell : 0 < (d.ell : ℝ) := by exact_mod_cast hd.1
    have hnonneg : 0 ≤ (d.ell : ℝ) ^ a.n / covolume d.gamma.basis :=
      div_nonneg (pow_nonneg hell.le _) (covolume_nonneg _)
    change (targetCount d.gamma.basis d.delta d.ell v c : ℝ) <
      (d.ell : ℝ) ^ a.n / (4 * covolume d.gamma.basis) at hc
    rw [show (d.ell : ℝ) ^ a.n / (4 * covolume d.gamma.basis) =
      ((d.ell : ℝ) ^ a.n / covolume d.gamma.basis) / 4 by ring] at hc
    linarith [hsum.trans hj]
  calc
    _ ≤ μ.toOuterMeasure (⋃ b, A b) := μ.toOuterMeasure.mono hsub
    _ ≤ ∑ b, μ.toOuterMeasure (A b) :=
      MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure A
    _ ≤ ∑ _b : Fin a.n → Bool, (1 / 32768 : ℝ≥0∞) :=
      Finset.sum_le_sum (fun b _ => box_loss_le L6 a.valid.1 d hd (center b) hθ)
    _ = (2 : ℝ≥0∞) ^ a.n * (1 / 32768) := by
      simp [Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    _ ≤ (2 : ℝ≥0∞) ^ 8 * (1 / 32768) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    _ ≤ _ := by
      have h := ENNReal.ofReal_le_ofReal (show (2 : ℝ) ^ 8 * (1 / 32768) ≤ 1 / 36 by norm_num)
      simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ 8),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32768),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 36), ENNReal.ofReal_one] using h

private theorem midpoint_large_leFor (L6 : Literature.BoxPeriodization) (a : Input) (hn : 9 ≤ a.n)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (d : GridData a.n) (hd : Admissible d) (he : d.ell = chosenScale a.B a.valid)
    (hsub : latticeSubgroup a.B ≤ latticeSubgroup d.gamma.basis)
    (hθ : Analysis.theta d.gamma.basis d.ell ≤ 1 / (2 : ℝ) ^ h a.n) :
    (Geometry.gridShiftLaw d.gamma.basis hd.2.2.1 d.delta hd.2.1 hd.2.2.2.1).toOuterMeasure
      {c | (Geometry.targetCount d.gamma.basis d.delta d.ell v c : ℝ) <
        (d.ell : ℝ) ^ a.n / (4 * covolume d.gamma.basis)} ≤ 1 / 18 := by
  apply measure_le_of_toReal_le _ _ (by norm_num)
  have he' := (chosenScale_spec a.B a.valid).2.2
  rw [← he] at he'
  have hm := Geometry.shortest_target_midpoint_failure L6 a.B d.gamma.basis hd.2.2.1
    hd.2.1 hd.1 hd.2.2.2.1 (ell_grid hd) hsub v hv he' hθ
  have hη : (a.n : ℝ) * eta a.n ≤ (1 : ℝ) / 81 := by
    have hn' : (9 : ℝ) ≤ a.n := by exact_mod_cast hn
    have hn₀ : (a.n : ℝ) ≠ 0 := by linarith
    have heq : (a.n : ℝ) * eta a.n = 1 / (a.n : ℝ) ^ 2 := by
      unfold eta
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9) hn' 2])
  have hδ : 1 / (2 : ℝ) ^ h a.n ≤ 1 / (4096 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (parameter_pow_ge a.n).2
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  refine hm.trans ?_
  have hc : 4 * (a.n : ℝ) * eta a.n ≤ 4 * (1 / 81 : ℝ) := by linarith
  linarith

private theorem ideal_midpoint_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (uni : GridUniform) (d : GridData a.n) (hd : Admissible d)
    (he : d.ell = chosenScale a.B a.valid) {p : ℕ} {g : Gamma a.n}
    (hp : g.p = p) {u : GFH26a.V a.n p} (hu : u = fun i => (g.u i : ZMod p))
    (hlat : latticeSubgroup d.gamma.basis = Superlattice.superlattice a.B p (Superlattice.sampleLift u))
    (hgood : ¬badGamma a.B (chosenScale a.B a.valid) g)
    (hnarrow : a.n ≤ 8 → ¬narrowBad a p g) :
    (idealShift d).toOuterMeasure {z | fewMidpoints d z v} ≤ rootBudget a.n := by
  rw [idealShift_few_midpoints uni d hd]
  by_cases hn : a.n ≤ 8
  · have hrpos : 0 < (side a.n d.ell : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by linarith [hd.1] : 0 < d.ell / 4)
        (side_bounds a.valid.1 hd.1).1)
    have hθ : Analysis.theta d.gamma.basis (side a.n d.ell) ≤ 1 / (2 : ℝ) ^ h a.n := by
      rw [Geometry.sampled_basis_theta L6 a.B _ hd.2.2.1 p u hrpos hlat, hu, he]
      exact le_of_not_gt (hnarrow hn)
    rw [rootBudget, ite_eq_left hn]
    exact midpoint_small_leFor L6 a hn hv d hd he hθ
  · have hgood' : ¬badGamma a.B d.ell g := by rw [he]; exact hgood
    have hθ := sampled_theta_le L6 hd.2.2.1 hp hu hlat hd.1 hgood'
      (List.mem_cons_self (a := d.ell))
    have hsub : latticeSubgroup a.B ≤ latticeSubgroup d.gamma.basis := by
      rw [hlat]
      exact Superlattice.lattice_le_superlattice _ _ _
    rw [rootBudget, ite_eq_right hn]
    exact midpoint_large_leFor L6 a (by omega) hv d hd he hsub hθ

private theorem root_bad_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red) (uni : GridUniform)
    (ell : ℚ) (hscale : ell = chosenScale a.B a.valid)
    {p : ℕ} (prime : p.Prime) (hp : PrimeAt a ell p)
    {g g' : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hr : Except.ok g' ∈ (preprocess red a.S ell g).value.support)
    (hgood : ¬badGamma a.B (chosenScale a.B a.valid) g)
    (hnarrow : a.n ≤ 8 → ¬narrowBad a p g) :
    (root a.B g' ell).value.toOuterMeasure
      (okEvent {dz | fewMidpoints dz.1 dz.2 v}) ≤ rootBudget a.n := by
  let D : GridData a.n := ⟨g', ell, mesh a.B g'.p ell⟩
  by_cases hz : ∃ z, Except.ok (D, z) ∈ (root a.B g' ell).value.support
  · obtain ⟨z, hz⟩ := hz
    have he : ell ∈ scaleGrid a.B a.valid.1 := hscale.symm ▸ (chosenScale_spec a.B a.valid).1
    obtain ⟨hell, hd, _, u, _, hu, hlat⟩ := root_sample a red spec geom he prime hp hg hr hz
    have hshift := root_shift_le a.B g' ell v
    have hideal := ideal_midpoint_leFor L6 a hv uni D hd (hell.trans hscale)
      (gamma_prime_tag hg) hu hlat hgood hnarrow
    exact hshift.trans hideal
  · rw [root_event_empty a.B g' ell v hz]
    exact zero_le

private def rootFailureFor (a : Input) (v : Main.Vec a.n) (ell : ℚ) (p : ℕ) (g : Gamma a.n) :
    Set (Answer (GridData a.n × Main.Vec a.n)) :=
  if p.Prime ∧ ¬badGamma a.B ell g then
    okEvent {dz | fewMidpoints dz.1 dz.2 v}
  else ∅

private theorem mem_rootFailureFor (a : Input) (v : Main.Vec a.n) (ell : ℚ) (p : ℕ)
    (g : Gamma a.n) (d : GridData a.n) (z : Main.Vec a.n) :
    Except.ok (d, z) ∈ rootFailureFor a v ell p g ↔
      p.Prime ∧ ¬badGamma a.B ell g ∧ fewMidpoints d z v := by
  unfold rootFailureFor
  split_ifs with h
  · simp only [ok_mem_okEvent, Set.mem_ofPred_eq]
    exact ⟨fun hm => ⟨h.1, h.2, hm⟩, fun hm => hm.2.2⟩
  · exact ⟨False.elim, fun hm => h ⟨hm.1, hm.2.1⟩⟩

private theorem rootFailure_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red) (uni : GridUniform)
    (ell : ℚ) (he : ell = chosenScale a.B a.valid)
    {p : ℕ} (hp : PrimeAt a ell p)
    {g g' : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hr : Except.ok g' ∈ (preprocess red a.S ell g).value.support)
    (hnarrow : p.Prime → a.n ≤ 8 → ¬narrowBad a p g) :
    (root a.B g' ell).value.toOuterMeasure (rootFailureFor a v ell p g) ≤ rootBudget a.n := by
  unfold rootFailureFor
  split_ifs with h
  · have hgood : ¬badGamma a.B (chosenScale a.B a.valid) g := he ▸ h.2
    exact root_bad_leFor L6 a hv red spec geom uni ell he h.1 hp hg hr hgood (hnarrow h.1)
  · simp

private theorem afterReduction_of_rootFailure_leFor (a : Input) (v : Main.Vec a.n)
    (ell : ℚ) (p : ℕ) (g g' : Gamma a.n) (best : Candidate a.B)
    (hf : (root a.B g' ell).value.toOuterMeasure (rootFailureFor a v ell p g) ≤ rootBudget a.n) :
    (trialAfterReduction best ⟨ell, none, some p, some g, none, none⟩ g').value.toOuterMeasure
      (trialEvent a.B v .midpoint) ≤ rootBudget a.n := by
  let t : Visit a.n := ⟨ell, none, some p, some g, none, none⟩
  let E := trialEvent a.B v .midpoint
  have herr (e : Stop) : (stopVisit best t e).value.toOuterMeasure E ≤ 0 :=
    empty_root v best t e rfl
  have hok (d : GridData a.n) (z : Main.Vec a.n) (hz : Except.ok (d, z) ∉ rootFailureFor a v ell p g) :
      (trialAfterRoot best t d z).value.toOuterMeasure E ≤ 0 :=
    afterRoot_le v best ell p g d z (fun ht => hz ((mem_rootFailureFor a v ell p g d z).mpr ht))
  exact reduction_bind_bad_le best t g' ell rfl (rootFailureFor a v ell p g) E
    (rootBudget a.n) hf herr hok

private theorem afterGamma_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red) (uni : GridUniform)
    (best : Candidate a.B) {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p)
    {g : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hnarrow : p.Prime → a.n ≤ 8 → ¬narrowBad a p g) :
    (trialAfterGamma red best ⟨chosenScale a.B a.valid, none, some p, some g, none, none⟩ g).value.toOuterMeasure
      (trialEvent a.B v .midpoint) ≤ rootBudget a.n := by
  unfold trialAfterGamma
  apply answer_bind_le
  · intro e _
    exact empty_root _ best _ e rfl
  intro g' hr
  exact afterReduction_of_rootFailure_leFor a v (chosenScale a.B a.valid) p g g' best
    (rootFailure_leFor L6 a hv red spec geom uni (chosenScale a.B a.valid) rfl hp hg hr hnarrow)

private theorem afterPrime_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red) (uni : GridUniform)
    (best : Candidate a.B) {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p) :
    (trialAfterPrime red best (chosenScale a.B a.valid) p).value.toOuterMeasure
      (trialEvent a.B v .midpoint) ≤ 1 / 18 := by
  let E := trialEvent a.B v .midpoint
  let D : Set (Answer (Gamma a.n)) :=
    {o | p.Prime ∧ a.n ≤ 8 ∧ o ∈ okEvent {g | narrowBad a p g}}
  have hD : (gamma a.B p).value.toOuterMeasure D ≤ drawBudget a.n := by
    by_cases h : p.Prime ∧ a.n ≤ 8
    · rw [drawBudget, ite_eq_left h.2]
      exact ((gamma a.B p).value.toOuterMeasure.mono (show D ⊆ _ from fun _ ho => ho.2.2)).trans
        (gamma_side_bad_le L6 a h.1 hp h.2)
    · have he : D = ∅ := by
        ext o
        constructor
        · exact fun ho => (h ⟨ho.1, ho.2.1⟩).elim
        · simp
      simp [he]
  unfold trialAfterPrime
  refine (measure_le_add_of_comp_bind _ _ D E (drawBudget a.n) (rootBudget a.n) hD ?_).trans
    (loss_budget a.n).le
  intro ans hg hsafe
  cases ans with
  | error e => exact empty_root _ best _ e rfl
  | ok g =>
    exact afterGamma_leFor L6 a hv red spec geom uni best hp hg
      (fun hprime hn hbad => hsafe ⟨hprime, hn, ok_mem_okEvent.mpr hbad⟩)

theorem trial_bad_leFor (L6 : Literature.BoxPeriodization) (a : Input)
    {v : Main.Vec a.n} (hv : IsShortestInfinity a.B v)
    (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red) (uni : GridUniform)
    (best : Candidate a.B) :
    (trial red (chosenScale a.B a.valid) best).value.toOuterMeasure
      (trialEvent a.B v .midpoint) ≤ 1 / 18 := by
  rw [trial_steps]
  apply answer_bind_le
  · intro e _
    exact empty_root _ best _ e rfl
  intro p hp
  exact afterPrime_leFor L6 a hv red spec geom uni best hp

end TargetMidpointLoss
end LinftySVP.Layered.Enumeration
