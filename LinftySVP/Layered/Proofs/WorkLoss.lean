import LinftySVP.Layered.Proofs.WorkMeans
import LinftySVP.Layered.Proofs.ResourceTrial

/-! Mean reservations for a reached internal merge and the shared-root
terminal search. The occurrence lists retain every repeated output. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Model LossProbability StopProbability ResourceProbability Moments LossGeometry
open scoped Classical ENNReal BigOperators
set_option maxHeartbeats 1500000

namespace WorkLoss

open private units units_pos mergeUnits merge_risk terminalUnits terminal_risk
  from LinftySVP.Layered.Proofs.WorkReservations
open private idealShift_grid from LinftySVP.Layered.Proofs.MergeMoments

open private envelope merge_mean terminal_mean mean_mul_right from LinftySVP.Layered.Proofs.WorkMeans
open private gammaVisit from LinftySVP.Layered.Proofs.ResourceTrial

private theorem tree_work (a : Input) (d : GridData a.n) (hd : Admissible d)
    (tm : TreeMoments) (tc : TreeComparison) :
    mean (idealShift d) (fun z => risk (build a.S d (treeDepth a.n) z) .work) ≤
      ↑(2^treeDepth a.n-1 : ℕ) * ((envelope a.n : ℝ≥0∞)*(units a.n : ℝ≥0∞)⁻¹) := by
  refine build_average hd tc .work (by decide) _ (fun z =>
    risk_eq_zero (leaf_avoids a.S d z (by decide) (by decide)))
      (fun k _ xs ys => ↑(mergeUnits (rationalWidth a.n d.ell (treeDepth a.n-(k+1)+1)) xs ys) *
        (units a.n : ℝ≥0∞)⁻¹) ?_ (merge_mean a d hd tm) _ le_rfl
  intro k _ z _ xs ys
  exact merge_risk a.S d _ xs ys

private theorem work_budget (n : ℕ) (hn : 1 ≤ n) :
    (2 * (↑(2^treeDepth n-1 : ℕ) * ((envelope n : ℝ≥0∞)*(units n : ℝ≥0∞)⁻¹)) +
      (envelope n : ℝ≥0∞)*(units n : ℝ≥0∞)⁻¹) ≤ 1/36 := by
  have hQ : 2*(2^treeDepth n-1)+1 ≤ Q n := by
    rw [treeDepth_eq, Q, pow_add]
    have hp : 0 < (2 : ℕ)^computedDepth n := Nat.two_pow_pos _
    norm_num only [Nat.reducePow]
    omega
  have hpow : Q n * 1152 ≤ 2^(2*h n) := by
    have ha : 1152 ≤ (n+2)^10 := (by decide : 1152 ≤ 3^10).trans
      (Nat.pow_le_pow_left (by omega) _)
    exact ((Nat.mul_le_mul_left _ ha).trans (parameter_le_two_pow_h n)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h₁ : (2 : ℝ) * ↑(2^treeDepth n-1 : ℕ) + 1 ≤ Q n := by exact_mod_cast hQ
  have h₂ : (Q n : ℝ)*1152 ≤ 2^(2*h n) := by exact_mod_cast hpow
  have hU : (units n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (units_pos n).ne'
  have hR := ENNReal.mul_ne_top (show (envelope n : ℝ≥0∞) ≠ ⊤ by simp) (ENNReal.inv_ne_top.mpr hU)
  have hL := ENNReal.mul_ne_top (show (2 : ℝ≥0∞) ≠ ⊤ by simp)
    (ENNReal.mul_ne_top (show ((2^treeDepth n-1:ℕ):ℝ≥0∞) ≠ ⊤ by simp) hR)
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hL,hR⟩) (by finiteness)).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_add hL hR]
  have hE : (envelope n : ℝ) * (units n : ℝ)⁻¹ = 32 / (2 : ℝ)^(2*h n) := by
    simpa [envelope,units,ReservationCaps.perSearchMeanEnvelope,ReservationCaps.Wmax,div_eq_mul_inv,mul_assoc]
      using ReservationCaps.perSearchMeanEnvelope_div_Wmax 32 n 1 (by decide)
  rw [hE]
  change _ ≤ (1 : ℝ)/36
  calc
    _ = ((2 : ℝ)*↑(2^treeDepth n-1 : ℕ)+1)*(32/(2 : ℝ)^(2*h n)) := by ring
    _ ≤ (Q n : ℝ)*(32/(2 : ℝ)^(2*h n)) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith

private theorem work_average (a : Input) (d : GridData a.n) (hd : Admissible d)
    (tm : TreeMoments) (tc : TreeComparison) (b : Candidate a.B) (w : Visit a.n)
    [Fact d.gamma.p.Prime] (he : d.ell = chosenScale a.B a.valid)
    (hΓ : latticeSubgroup d.gamma.basis = Superlattice.superlattice a.B d.gamma.p (fun i => (d.gamma.u i : ℤ)))
    (j : Fin a.n) (hj : pivot d.gamma.u = some j) (hj' : (d.gamma.u j : ZMod d.gamma.p) ≠ 0)
    (hvol : covolume d.gamma.basis ≤ (d.ell : ℝ)^a.n*(8/9 : ℝ)^a.n/(2 : ℝ)^(4*h a.n)) :
    mean (idealShift d) (fun z => (trialAfterRoot b w d z).value.toOuterMeasure (ResourceTrial.stopped .work)) ≤
      1/36 := by
  let k := treeDepth a.n
  calc
    _ ≤ mean (idealShift d) (fun z => 2*risk (build a.S d k z) .work +
        mean (idealBuild d k z) (fun xs => mean (idealBuild d k z) (fun ys =>
          (terminalUnits (B := a.B) d z xs ys : ℝ≥0∞)*(units a.n : ℝ≥0∞)⁻¹))) := by
      apply mean_mono
      intro z hz
      exact ResourceTrial.after_root_le b w .work d z (tc a d hd k le_rfl z (idealShift_grid d hd.2.2.2.1 hz))
        _ (fun xs ys => terminal_risk d z xs ys b)
    _ ≤ _ := by
      rw [mean_add]
      have ht := terminal_mean a d hd tm he hΓ j hj hj' hvol
      have hb := tree_work a d hd tm tc
      rw [show mean (idealShift d) (fun z => 2*risk (build a.S d k z) .work) =
          2 * mean (idealShift d) (fun z => risk (build a.S d k z) .work) by
        simp_rw [mul_comm (2 : ℝ≥0∞), mean_mul_right]]
      exact (add_le_add (mul_le_mul_of_nonneg_left hb zero_le) ht).trans (work_budget _ a.valid.1)

private theorem admissible_trial (a : Input) (red : Reduction) (spec : ReductionSpec red)
    (tm : TreeMoments) (tc : TreeComparison) (b : Candidate a.B) (p : ℕ) (hp : p.Prime)
    (hpr : PrimeAt a (chosenScale a.B a.valid) p) (g g' : Gamma a.n)
    (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hg' : Except.ok g' ∈ (preprocess red a.S (chosenScale a.B a.valid) g).value.support)
    (d : GridData a.n) (hd' : d = ⟨g',chosenScale a.B a.valid,mesh a.B g'.p (chosenScale a.B a.valid)⟩)
    (hd : Admissible d) :
    mean (idealShift d) (fun z => (trialAfterRoot b
      (gammaVisit (chosenScale a.B a.valid) p g) d z).value.toOuterMeasure
        (ResourceTrial.stopped .work)) ≤ 1/36 := by
  let ell := chosenScale a.B a.valid
  subst d
  obtain ⟨hp',_,u,hu,heq,hΓ⟩ :=
    reduced_sample a red spec (chosenScale_spec a.B a.valid).1 hp hpr hg hg'
  obtain ⟨A, _, hA, _⟩ := reduced_return hg'
  have huTag : g'.u = g.u := by rw [hA]
  subst p
  letI : Fact g'.p.Prime := ⟨hp⟩
  have hU (i : Fin a.n) : g'.u i < g'.p := by
    rw [huTag]
    exact gamma_digits hp.pos hg i
  have hu' : u = (fun i => (g'.u i : ZMod g'.p)) := by rwa [huTag]
  have hLift : Superlattice.sampleLift u = fun i => (g'.u i : ℤ) := by
    funext i
    simp only [Superlattice.sampleLift, hu', ZMod.val_natCast_of_lt (hU i)]
  have hbound : covolume g'.basis ≤ (ell : ℝ)^a.n*(8/9 : ℝ)^a.n/(2 : ℝ)^(4*h a.n) := by
    rw [Geometry.sampled_basis_covolume a.B g'.basis a.valid.2 hd.2.2.1 u hu hΓ]
    exact Superlattice.ForcedTerm.covolume_div_prime_le a.B (by exact_mod_cast hd.1) hp.pos
      (SuperlatticeLoss.prime_at_lower hpr)
  cases hj : pivot g'.u with
  | none =>
    exfalso
    apply hu
    rw [hu']
    funext i
    simp [(by simpa using List.find?_eq_none.mp hj i (by simp))]
  | some j =>
    have hne : g'.u j ≠ 0 := by simpa using List.find?_some hj
    have hj' : (g'.u j : ZMod g'.p) ≠ 0 := by
      intro hz
      exact hne (by simpa [ZMod.val_natCast_of_lt (hU j)] using congrArg ZMod.val hz)
    rw [hLift] at hΓ
    exact work_average a _ hd tm tc b _ rfl hΓ j hj hj' hbound

end WorkLoss

variable (image : Image)

theorem workLoss_holds : ForReductions fun r => GridGeometry r → TreeMoments → TreeComparison → InterruptionLoss r .work image.cutoff.value := by
  intro red spec geom tm tc a _
  apply ResourceTrial.basic_le a red .work (1/36)
  intro best
  apply ResourceTrial.trial_le a red best geom .work (Or.inr rfl) (1/36)
  exact WorkLoss.admissible_trial a red spec tm tc best

end LinftySVP.Layered.Main
