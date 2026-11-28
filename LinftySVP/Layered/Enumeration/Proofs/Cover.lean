import LinftySVP.Layered.Enumeration.Reports
import LinftySVP.Layered.Enumeration.Projection
import LinftySVP.Layered.Enumeration.Proofs.TargetLosses
import LinftySVP.Layered.Proofs.CappedTree
import LinftySVP.Layered.Proofs.MergeMoments
import LinftySVP.Layered.Proofs.BoxPeriodization.Theorem
import LinftySVP.Layered.Proofs.Banaszczyk.Transference
import LinftySVP.Layered.Proofs.CubeMinkowski
import LinftySVP.Layered.Proofs.Gamma
import LinftySVP.Layered.Proofs.C5.Geometry

/-! Same-run coverage and the one-basic-run probability of reporting a given
shortest vector. Both relations use its oriented difference. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm LinftySVP.Layered.Main LinftySVP.Layered.Main.Model Moments
open private labels_agree answer_support from LinftySVP.Layered.Proofs.Cover
open scoped Classical ENNReal

variable {n : ℕ} {B : RationalBasis n} {v : Vec n}

private theorem scheduled_hit (hb : ValidInput B) (hv : IsShortestInfinity B v)
    (d : GridData n) (z : Vec n) (xs ys : List (Vec n))
    (hp : ∃ x ∈ xs, ∃ y ∈ ys, x - y = v ∧ Geometry.targetCompatible d.ell x y) :
    v ∈ reportSet B (scheduledReports B d z xs ys) := by
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  obtain ⟨x, hx, y, hy, he, hc⟩ := hp
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  change L.value i - R.value j = v at he
  change Geometry.targetCompatible d.ell (L.value i) (R.value j) at hc
  have hc' : Search.Terminal.Compatible (inside d.ell) (L.value i) (R.value j) := by
    simpa only [Search.Terminal.Compatible, inside, decide_eq_true_eq, Geometry.targetCompatible,
      Geometry.targetCoordinate, Set.mem_Ico, neg_div] using hc
  have hij := (Search.Terminal.mem_reports L R (label B d.gamma z) (inside d.ell)
    (Search.Terminal.threshold n) (i,j)).2 ⟨labels_agree hb.2 d.gamma z (he.symm ▸ hv.1), hc'⟩
  apply (mem_reportSet_iff hb _ v).2
  exact ⟨⟨ReportOccurrence.ofPair L R (i,j), List.mem_map.mpr ⟨(i,j), hij, rfl⟩, he⟩, hv.1, hv.2.1⟩

/-- A completed scale supplies its actual lists and all their guarded callbacks. -/
private theorem observation_complete (r : Reduction) (B : RationalBasis n) (ell : ℚ) :
    ∀ s ∈ (trialObservation r B ell).value.support, s.visit.ell = ell ∧
      (s.visit.stop = none → ∃ d z xs ys, d.ell = ell ∧ (xs,ys) ∈ s.visit.trees ∧
        s.processed = scheduledReports B d z xs ys) := by
  let P (s : TrialObservation n) := s.visit.ell = ell ∧
    (s.visit.stop = none → ∃ d z xs ys, d.ell = ell ∧ (xs,ys) ∈ s.visit.trees ∧
      s.processed = scheduledReports B d z xs ys)
  have failed (w : Visit n) (he : w.ell = ell) (e : Stop) :
      ∀ s ∈ (Comp.pure (⟨{w with stop := some e}, []⟩ : TrialObservation n)).value.support, P s := by
    intro s hs
    simp only [Comp.value_pure, PMF.mem_support_pure_iff] at hs
    subst s
    exact ⟨he, by simp⟩
  change ∀ s ∈ (trialObservation r B ell).value.support, P s
  unfold trialObservation
  apply answer_support
  · exact failed _ rfl
  intro p _
  apply answer_support
  · exact failed _ rfl
  intro g _
  apply answer_support
  · exact failed _ rfl
  intro g' _
  apply answer_support
  · exact failed _ rfl
  rintro ⟨d,z⟩ hroot
  apply answer_support
  · exact failed _ rfl
  intro xs _
  apply answer_support
  · exact failed _ rfl
  intro ys _ s hs
  simp only [costed_value, PMF.mem_support_pure_iff] at hs
  subst s
  exact ⟨rfl, fun hnone => ⟨d, z, xs, ys, congrArg GridData.ell (root_return hroot).1,
    by simp, (terminalTrace_prefix B _ _ d z xs ys).2 hnone⟩⟩

theorem trial_report_covered (hb : ValidInput B) (hv : IsShortestInfinity B v)
    (r : Reduction) (ell : ℚ) (b : Candidate B) (m : MinSet B) (s : TrialReportResult B)
    (hs : s ∈ (trialReports r ell b m).value.support) :
    s.visit.ell = ell ∧ (v ∈ s.reports ∨ ∃ i, badVisit B v s.visit i) := by
  rw [trialReports, value_mapC] at hs
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
  obtain ⟨he, hcomplete⟩ := observation_complete r B ell o ho
  refine ⟨he, ?_⟩
  change v ∈ reportSet B o.processed ∨ ∃ i, badVisit B v o.visit i
  by_cases hp : ∀ p ∈ o.visit.tested, p.Prime
  · by_cases hg : ∀ g ∈ o.visit.draw, ¬badGamma B o.visit.ell g
    · cases hs : o.visit.stop with
      | some e =>
        right
        cases e with
        | prime => exact ⟨.prime, Or.inl hs⟩
        | basis => exact ⟨.superlattice, hp, Or.inl hs⟩
        | random => exact ⟨.finiteRandom, hs⟩
        | list => exact ⟨.resource, hp, hg, Or.inl hs⟩
        | work => exact ⟨.resource, hp, hg, Or.inr hs⟩
      | none =>
        by_cases hm : ∀ dz ∈ o.visit.rooted, ¬fewMidpoints dz.1 dz.2 v
        · obtain ⟨d, z, xs, ys, hd, ht, hps⟩ := hcomplete hs
          by_cases hm' : missedPair o.visit.ell v xs ys
          · exact Or.inr ⟨.extraction, hp, hs, hg, hm, (xs,ys), ht, hm'⟩
          · left
            rw [hps]
            apply scheduled_hit hb hv
            rw [hd, ← he]
            exact Classical.not_not.mp hm'
        · push Not at hm
          exact Or.inr ⟨.midpoint, hp, hg, hm⟩
    · push Not at hg
      exact Or.inr ⟨.superlattice, hp, Or.inr hg⟩
  · push Not at hp
    exact Or.inr ⟨.prime, Or.inr hp⟩

private def HitOrBad (B : RationalBasis n) (hb : ValidInput B) (v : Vec n) (s : BasicReportResult B) :=
  v ∈ s.reports ∨ ∃ i, s.erase ∈ badFor B hb v i

private theorem step_covered (hb : ValidInput B) (hv : IsShortestInfinity B v)
    (r : Reduction) (ell : ℚ) (acc : Comp (BasicReportResult B))
    (h : ell = chosenScale B hb ∨ ∀ s ∈ acc.value.support, HitOrBad B hb v s) :
    ∀ s ∈ (reportScaleStep r acc ell).value.support, HitOrBad B hb v s := by
  intro s hs
  rw [reportScaleStep, Comp.value_bind] at hs
  obtain ⟨prev, hp, hs⟩ := (PMF.mem_support_bind_iff ..).mp hs
  rw [Comp.value_pay, value_mapC] at hs
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
  rcases h with hell | h
  · obtain ⟨he, ht' | ⟨i, hi⟩⟩ := trial_report_covered hb hv r ell prev.best prev.minima t ht
    · exact Or.inl (Finset.mem_union_right _ ht')
    · exact Or.inr ⟨i, t.visit, List.mem_cons_self, he.trans hell, hi⟩
  · rcases h prev hp with hw | ⟨i, a, ha, he, hi⟩
    · exact Or.inl (Finset.mem_union_left _ hw)
    · exact Or.inr ⟨i, a, List.mem_cons_of_mem _ ha, he, hi⟩

private theorem scales_covered (hb : ValidInput B) (hv : IsShortestInfinity B v)
    (r : Reduction) (scales : List ℚ) (acc : Comp (BasicReportResult B))
    (h : chosenScale B hb ∈ scales ∨ ∀ s ∈ acc.value.support, HitOrBad B hb v s) :
    ∀ s ∈ (scales.foldl (reportScaleStep r) acc).value.support, HitOrBad B hb v s := by
  induction scales generalizing acc with
  | nil => exact h.resolve_left (by simp)
  | cons ell scales ih =>
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with he | ht
      · exact Or.inr (step_covered hb hv r ell acc (Or.inl he.symm))
      · exact Or.inl ht
    · exact Or.inr (step_covered hb hv r ell acc (Or.inr h))

def CoveredFor (r : Reduction) : Prop :=
  ∀ (a : Input) (v : Vec a.n), IsShortestInfinity a.B v →
    ∀ s ∈ (basicReports r a.B a.valid).value.support,
      v ∉ s.reports → ∃ i, s.erase ∈ badFor a.B a.valid v i

theorem coveredFor_holds (r : Reduction) : CoveredFor r := by
  intro a v hv s hs hmiss
  have hscale := (scaleGrid_coverage a.B a.valid.1 a.valid.2).choose_spec.1
  exact (scales_covered a.valid hv r _ _ (Or.inl hscale) s hs).resolve_left hmiss

theorem basic_report_success_of_losses (r : Reduction) {N : ℕ}
    (loss : ∀ i, LossAtFor r i N) (a : Input) (hn : N ≤ a.n)
    (v : Vec a.n) (hv : IsShortestInfinity a.B v) :
    (2 / 3 : ℝ≥0∞) ≤ (basicReports r a.B a.valid).value.toOuterMeasure (reported a.B v) := by
  apply LinftySVP.Main.basic_run_success_of_six_errors _ _ (fun i => BasicReportResult.erase ⁻¹' badFor a.B a.valid v i)
  · exact coveredFor_holds r a v hv
  · intro i
    rw [← PMF.toOuterMeasure_map_apply, erase_basic_value]
    exact loss i a hn v hv

private theorem tree_moments : TreeMoments := by
  intro n d hn hd k hk
  induction k with
  | zero => exact leafMoments_holds n d hn hd
  | succ k ih =>
    exact mergeMoments_holds Proofs.boxPeriodization_holds quotientUniform_holds
      n d hn hd k (by omega) (ih (by omega))

/-- Uniform over all valid inputs and all shortest targets. The published
per-target estimates allow the common dimension threshold to be zero. -/
theorem basic_report_success (r : Reduction) (hr : ReductionSpec r) (a : Input)
    (v : Vec a.n) (hv : IsShortestInfinity a.B v) :
    (2 / 3 : ℝ≥0∞) ≤ (basicReports r a.B a.valid).value.toOuterMeasure (reported a.B v) := by
  apply basic_report_success_of_losses r (N := 0) _ a (Nat.zero_le _) v hv
  exact allLossesFor_holds Proofs.weakPrimeDensity_holds
    (compositeAcceptance_of_card Proofs.MillerRabin.millerRabinError_holds)
    Proofs.cubeMinkowski_holds Proofs.euclideanTransference_holds Proofs.boxPeriodization_holds
    gammaSpan_holds quotientUniform_holds tree_moments cappedTree_holds r hr

end LinftySVP.Layered.Enumeration
