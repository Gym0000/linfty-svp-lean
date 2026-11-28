import LinftySVP.Layered.Enumeration.Proofs.Cardinality
import LinftySVP.Layered.Enumeration.Proofs.TargetMidpointLoss
import LinftySVP.Layered.Enumeration.Proofs.TargetExtractionLoss
import LinftySVP.Layered.Proofs.PrimeLoss
import LinftySVP.Layered.Proofs.FiniteRandomLoss
import LinftySVP.Layered.Proofs.ListLoss
import LinftySVP.Layered.Proofs.WorkLoss

/-!
# Per-target failure bounds for all six failure sources

Packages the uniform `1/18` per-target failure bounds `LossAtFor` (and `1/36`
list/work interruption bounds) for an arbitrary shortest vector
`v` (`IsShortestInfinity a.B v`) on the existing counted `basic` execution,
holding at any dimension threshold `N` (in particular `N = 0` and `N = 2`).
-/

noncomputable section

namespace LinftySVP.Layered.Enumeration

open Algorithm Structured
open LinftySVP.Layered.Main
open LinftySVP.Layered.Main.Model
open LinftySVP.Layered.Main.LossProbability
open scoped Classical ENNReal

/-- Per-target failure event at the chosen scale for an arbitrary vector `v`. -/
def badFor {n : ℕ} (B : RationalBasis n) (hb : ValidInput B) (v : Vec n)
    (i : SourceOfFailure) : Set (BasicResult B) :=
  {s | ∃ a ∈ s.visits, a.ell = chosenScale B hb ∧ badVisit B v a i}

/-- Uniform `1/18` failure bound quantified over every shortest vector `v`. -/
def LossAtFor (red : Reduction) (i : SourceOfFailure) (N : ℕ) : Prop :=
  ∀ a : Input, N ≤ a.n → ∀ v : Vec a.n, IsShortestInfinity a.B v →
    (basic red a.B a.valid).value.toOuterMeasure (badFor a.B a.valid v i) ≤ (1 / 18 : ℝ≥0∞)

section ScaleFold

open private scaleStep trial_tag from LinftySVP.Layered.Proofs.LossProbability

private theorem fold_scales_badFor_le {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    (v : Vec n) (r : Reduction) (i : SourceOfFailure) (e : ℝ≥0∞)
    (h : ∀ b : Candidate B,
      (trial r (chosenScale B hb) b).value.toOuterMeasure (trialEvent B v i) ≤ e)
    (scales : List ℚ) (hs : scales.Nodup) (acc : Comp (BasicResult B))
    (ha : acc.value.toOuterMeasure (badFor B hb v i) ≤
      if chosenScale B hb ∈ scales then 0 else e) :
    (scales.foldl (scaleStep r) acc).value.toOuterMeasure (badFor B hb v i) ≤ e := by
  induction scales generalizing acc with
  | nil => simpa using ha
  | cons ell scales ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp hs
    apply ih hnd
    by_cases hell : ell = chosenScale B hb
    · subst ell
      simp only [hne, ite_false]
      unfold scaleStep
      refine (measure_le_add_of_comp_bind _ _ _ _ 0 e (by simpa using ha) ?_).trans (by simp)
      intro st _ hst
      rw [Comp.value_pay, value_mapC, PMF.toOuterMeasure_map_apply]
      refine (PMF.toOuterMeasure_mono _ ?_).trans (h st.best)
      rintro ⟨b, wv⟩ ⟨⟨w, hw, he, hi⟩, _⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hi
      · exact (hst ⟨w, hw, he, hi⟩).elim
    · have ha' : acc.value.toOuterMeasure (badFor B hb v i) ≤
          if chosenScale B hb ∈ scales then 0 else e := by
        simpa [show chosenScale B hb ≠ ell from fun h => hell h.symm] using ha
      unfold scaleStep
      refine (measure_le_add_of_comp_bind _ _ _ _ _ 0 ha' ?_).trans (by simp)
      intro st _ hst
      rw [Comp.value_pay, value_mapC, PMF.toOuterMeasure_map_apply]
      apply le_of_eq
      apply measure_eq_zero
      rintro ⟨b, wv⟩ hv' ⟨w, hw, he, hi⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hell ((trial_tag r ell st.best (b, w) hv').symm.trans he)
      · exact hst ⟨w, hw, he, hi⟩

theorem basic_badFor_le {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    (v : Vec n) (r : Reduction) (i : SourceOfFailure) (e : ℝ≥0∞)
    (h : ∀ b : Candidate B,
      (trial r (chosenScale B hb) b).value.toOuterMeasure (trialEvent B v i) ≤ e) :
    (basic r B hb).value.toOuterMeasure (badFor B hb v i) ≤ e := by
  apply fold_scales_badFor_le hb v r i e h _ (scaleGrid_nodup B hb)
  rw [Comp.value_pure, PMF.toOuterMeasure_pure_apply]
  rw [ite_eq_right (by simp [badFor])]
  exact zero_le

end ScaleFold

section Prime

open private trial_le from LinftySVP.Layered.Proofs.PrimeLoss

theorem primeLossFor_holds {N : ℕ} :
    Nonempty Literature.WeakPrimeDensity → CompositeAcceptance →
      ForReductions fun r => LossAtFor r .prime N := by
  intro _ he red _ a _ v _
  apply basic_badFor_le a.valid v red .prime (1 / 18)
  exact fun best => trial_le a.valid.1 he v (chosenScale a.B a.valid) red best

end Prime

section Superlattice

open private trial_bad_le from LinftySVP.Layered.Proofs.SuperlatticeLoss

theorem superlatticeLossFor_holds {N : ℕ} :
    Literature.CubeMinkowski → Literature.EuclideanTransference →
      Literature.BoxPeriodization → GammaSpan →
        ForReductions fun r => LossAtFor r .superlattice N := by
  intro L4 L5 L6 span red spec a _ v _
  apply basic_badFor_le a.valid v red .superlattice (1 / 18)
  exact trial_bad_le L4 L5 L6 span a red spec

end Superlattice

theorem midpointLossFor_holds {N : ℕ} :
    Literature.BoxPeriodization → ForReductions fun r =>
      GridGeometry r → GridUniform → LossAtFor r .midpoint N := by
  intro L6 red spec geom uni a _ v hv
  apply basic_badFor_le a.valid v red .midpoint (1 / 18)
  exact TargetMidpointLoss.trial_bad_leFor L6 a hv red spec geom uni

theorem extractionLossFor_holds {N : ℕ} :
    Literature.BoxPeriodization → ForReductions fun r =>
      GridGeometry r → TreeMoments → TreeComparison → LossAtFor r .extraction N := by
  intro L6 red spec geom tm tc a _ v hv
  apply basic_badFor_le a.valid v red .extraction (1 / 18)
  exact TargetExtractionLoss.trial_leFor L6 a hv red spec geom tm tc

section ListInterruption

open private list_average from LinftySVP.Layered.Proofs.ListLoss

theorem listLossFor_holds {N : ℕ} :
    ForReductions fun r => GridGeometry r → TreeMoments → TreeComparison →
      InterruptionLoss r .list N := by
  intro red _ geom tm tc a _
  apply ResourceTrial.basic_le a red .list (1 / 36)
  intro best
  apply ResourceTrial.trial_le a red best geom .list (Or.inl rfl) (1 / 36)
  intro p hp hpr g g' hg hg' d hdata hd
  exact list_average a d hd tm tc best _

end ListInterruption

section WorkInterruption

open private admissible_trial from LinftySVP.Layered.Proofs.WorkLoss

theorem workLossFor_holds {N : ℕ} :
    ForReductions fun r => GridGeometry r → TreeMoments → TreeComparison →
      InterruptionLoss r .work N := by
  intro red spec geom tm tc a _
  apply ResourceTrial.basic_le a red .work (1 / 36)
  intro best
  apply ResourceTrial.trial_le a red best geom .work (Or.inr rfl) (1 / 36)
  exact admissible_trial a red spec tm tc best

end WorkInterruption

theorem resourceLossFor_of_interruptions {N : ℕ} {red : Reduction}
    (hlist : InterruptionLoss red .list N) (hwork : InterruptionLoss red .work N) :
    LossAtFor red .resource N := by
  intro a ha v _
  let μ := (basic red a.B a.valid).value.toOuterMeasure
  have sub : badFor a.B a.valid v .resource ⊆ Interrupted a .list ∪ Interrupted a .work := by
    rintro s ⟨w, hw, he, hp, hg, hs | hs⟩
    · exact Or.inl ⟨w, hw, he, hp, hg, hs⟩
    · exact Or.inr ⟨w, hw, he, hp, hg, hs⟩
  calc
    μ (badFor a.B a.valid v .resource) ≤ μ (Interrupted a .list ∪ Interrupted a .work) :=
      μ.mono sub
    _ ≤ μ (Interrupted a .list) + μ (Interrupted a .work) :=
      MeasureTheory.measure_union_le (μ := μ) _ _
    _ ≤ 1 / 36 + 1 / 36 := add_le_add (hlist a ha) (hwork a ha)
    _ = 1 / 18 := by
      rw [show (1 / 36 : ℝ≥0∞) = ENNReal.ofReal (1 / 36 : ℝ) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (1 / 36 + 1 / 36 : ℝ) = 1 / 18 by norm_num,
        ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num

theorem resourceLossFor_holds {N : ℕ} :
    ForReductions fun r => GridGeometry r → TreeMoments → TreeComparison →
      LossAtFor r .resource N := by
  intro red spec geom tm tc
  exact resourceLossFor_of_interruptions
    (listLossFor_holds red spec geom tm tc)
    (workLossFor_holds red spec geom tm tc)

section FiniteRandom

open private trial_le from LinftySVP.Layered.Proofs.FiniteRandomLoss

theorem finiteRandomLossFor_holds {N : ℕ} :
    ForReductions fun r => LossAtFor r .finiteRandom N := by
  intro red _ a _ v _
  apply basic_badFor_le a.valid v red .finiteRandom (1 / 18)
  exact fun best => trial_le a.valid _ (chosenScale_spec a.B a.valid).1 v red best

end FiniteRandom

/-- All six per-target failure bounds hold uniformly at every dimension cutoff `N`. -/
theorem allLossesFor_holds {N : ℕ}
    (wpd : Nonempty Literature.WeakPrimeDensity)
    (ca : CompositeAcceptance)
    (cm : Literature.CubeMinkowski)
    (et : Literature.EuclideanTransference)
    (bp : Literature.BoxPeriodization)
    (span : GammaSpan)
    (uni : GridUniform)
    (tm : TreeMoments)
    (tc : TreeComparison) :
    ForReductions fun r => ∀ j : SourceOfFailure, LossAtFor r j N := by
  intro red spec j
  have geom := gridGeometry_of_span red span spec
  cases j with
  | prime => exact primeLossFor_holds wpd ca red spec
  | superlattice => exact superlatticeLossFor_holds cm et bp span red spec
  | midpoint => exact midpointLossFor_holds bp red spec geom uni
  | extraction => exact extractionLossFor_holds bp red spec geom tm tc
  | resource => exact resourceLossFor_holds red spec geom tm tc
  | finiteRandom => exact finiteRandomLossFor_holds red spec

end LinftySVP.Layered.Enumeration
