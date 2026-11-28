import LinftySVP.Layered.Proofs.ResourceTrial
import LinftySVP.Layered.Proofs.ListMoments

/-! A list guard stops at the first excess occurrence. The remaining
uncapped retention trials can only increase the length. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Model LossProbability StopProbability ResourceProbability Moments
open scoped Classical ENNReal BigOperators

namespace ListLoss

open private tree_list_le cap_budget from LinftySVP.Layered.Proofs.ListMoments
open private idealShift_grid from LinftySVP.Layered.Proofs.MergeMoments

private theorem list_average (a : Input) (d : GridData a.n) (hd : Admissible d)
    (tm : TreeMoments) (tc : TreeComparison) (b : Candidate a.B) (w : Visit a.n) :
    mean (idealShift d) (fun z => (trialAfterRoot b w d z).value.toOuterMeasure (ResourceTrial.stopped .list)) ≤
      1/36 := by
  calc
    _ ≤ mean (idealShift d) (fun z => 2 * risk (build a.S d (treeDepth a.n) z) .list) := by
      apply mean_mono
      intro z hz
      have h := ResourceTrial.after_root_le b w .list d z
        (tc a d hd _ le_rfl z (idealShift_grid d hd.2.2.2.1 hz)) (fun _ _ => 0) ?_
      · simpa only [mean_const, add_zero] using h
      intro xs ys
      apply le_of_eq
      exact measure_eq_zero (fun out ho hout => terminal_stop d z xs ys b .list (by decide) out ho hout)
    _ = 2 * mean (idealShift d) (fun z => risk (build a.S d (treeDepth a.n) z) .list) := by
      simp only [mean]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      ac_rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_left (tree_list_le a d hd tm tc) zero_le).trans (cap_budget _ a.valid.1)

end ListLoss

variable (image : Image)

theorem listLoss_holds : ForReductions fun r => GridGeometry r → TreeMoments → TreeComparison → InterruptionLoss r .list image.cutoff.value := by
  intro red _ geom tm tc a _
  apply ResourceTrial.basic_le a red .list (1/36)
  intro best
  apply ResourceTrial.trial_le a red best geom .list (Or.inl rfl) (1/36)
  intro p hp hpr g g' hg hg' d hdata hd
  exact ListLoss.list_average a d hd tm tc best _

end LinftySVP.Layered.Main
