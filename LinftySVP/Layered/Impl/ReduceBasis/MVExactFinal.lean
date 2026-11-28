import LinftySVP.Layered.Impl.ReduceBasis.MVExactFinalInitial
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFinalVisits
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitProjectionV7
import LinftySVP.Layered.Assembly.FinalC5Parts3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

/-- Inputs from rb, ckern4, rbs, rbc and rbv for the concrete reservation.
The short phases use the basic provider determined by the supplied prepared endpoint. -/
structure ExactFinalParts where
  R : UniformPreparedResources
  endpoint : UniformPreparedSpec.Endpoint R
  wordLaw : ReservePreparedWordLaw R
  kernel : Kern4Rule := @Kern4.lllRegsP_any₂
  short : FinalShortPhases endpoint
  projection : ∀ {m d} (p : ℕ) (B : Mat m d), 257 < p → SlideOracleV2.Admissible B →
    ∀ {j}, j < d → ∀ w, (reserveStar.budget p B).fits w →
      ExecutesIn w (code (seqs projectionParts)) (iterationInput p B d j) := @visitProjection
  numerical : ∀ {m d} (p : ℕ) (B : Mat m d), 257 < p → SlideOracleV2.Admissible B →
    ∀ {j}, j < d → ∀ w, (reserveStar.budget p B).fits w → VisitNumericalIn p B j w
  branch : ∀ {m d} (p : ℕ) (B : Mat m d), 257 < p → SlideOracleV2.Admissible B →
    ∀ {j}, j < d → ∀ w, (reserveStar.budget p B).fits w → VisitBranchShell p B j w

/-- Use the same paid visits for the physical prefix, its front count and the
run in each fitting window. The prepared tail is placed at that prefix's exit. -/
theorem reservedRuns_star_of_parts₂ {R} (ep : UniformPreparedSpec.Endpoint R)
    (glue : ∀ {m d} (p : ℕ) (B : Mat m d), 257 < p → SlideOracleV2.Admissible B →
      ∀ w, (reserveStar.budget p B).fits w → WindowStages R p B (reserveTop p B) w)
    (visits : ∀ {m d} (p : ℕ) (B : Mat m d), 257 < p → SlideOracleV2.Admissible B →
      VisitRunsAt p B reserveStar (visitAllowance B)) : ReservedRuns reserveStar := by
  have paid {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) (ad : SlideOracleV2.Admissible B)
      (j : ℕ) (hj : j < d) : paidVisit p B d (reserveTop p B) j (visitAllowance B j) :=
    ⟨reserveStar.budget p B, (visits p B hp ad).iteration j hj⟩
  have path {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B) (hp : 257 < p) :
      PrefixPath p B d (reserveStar.layout p B) := by
    have shape := reserve_visit_placement p B ad hp
    exact prefix_path_paid p B d _ (visitAllowance B) hp ad shape.boot shape.flatRoom
      (fun j hj => paid p B hp ad j (by simpa using hj))
  refine ⟨@path, ?_, ?_, ?_⟩
  · intro m d p B ad hp u pre
    have shape := reserve_visit_placement p B ad hp
    exact (front_count_of_visits p B _ (visitAllowance B) hp ad shape.boot shape.flatRoom
      (paid p B hp ad) u pre).trans (visits p B hp ad).debit
  · intro m d p B ad hp
    let l := reserveStar.layout p B
    exact ⟨_, ep.exact B (exitFrame l m d) (p+2*m*d+96) l.directory (by omega)
      ((path p B ad hp).2.1.trans (Nat.le_add_right ..))⟩
  · intro m d p B ad hp w fit
    exact InstallWindow.Runs.safety (exact_window_of_stages ep hp (glue p B hp ad w fit)
      (fun j hj => windowRun_of_public ((visits p B hp ad).iteration j hj w fit)))

theorem reservedRuns_star_final (parts : ExactFinalParts) : ReservedRuns reserveStar := by
  apply reservedRuns_star_of_parts₂ parts.endpoint
    (concreteGlue_of_parts parts.R parts.endpoint parts.wordLaw (reserveInitialLLL_of_kern4 parts.kernel))
  intro m d p B hp ad
  refine ⟨?_, visitAllowance_total B ad⟩
  intro j hj w fit
  exact visit_run_of_window_pieces₂ parts.endpoint parts.wordLaw parts.short p B hp ad hj w fit
    ⟨parts.projection p B hp ad hj w fit, visit_route_in p B hp ad hj w fit,
      parts.branch p B hp ad hj w fit, parts.numerical p B hp ad hj w fit⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact

namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl ReduceBasis MV.Exact

theorem main_of_final (parts : ExactFinalParts) :
    InfinitySVPSpec (programOfC5 Impl.ReduceBasis.reduceBasis) :=
  main_of_runs (reservedRuns_star_final parts)

end LinftySVP.Layered.Main.Assembly
