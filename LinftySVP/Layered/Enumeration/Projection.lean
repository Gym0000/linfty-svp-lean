import LinftySVP.Layered.Enumeration.Model
import LinftySVP.Layered.Proofs.Cover

/-! Exact value projections onto the frozen search, trial and basic experiment.
All report marginals include the original stopping information. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm LinftySVP.Layered.Main LinftySVP.Layered.Main.Model Moments
open scoped Classical
open private reportValues terminalGroup scaleStep from LinftySVP.Layered.Proofs.Cover

variable {n : ℕ} {B : RationalBasis n}

private def scalar (b : Candidate B) (t : TerminalTrace n) : SearchResult B :=
  ⟨shadowBest b t.processed, t.stop⟩

private theorem scan_value (fee : ℕ) (ps : List (ReportOccurrence n)) (left : ℕ) (b : Candidate B) :
    (terminalScan fee (ps.map fun p => (p.left, p.right)) left b).value =
      PMF.pure (scalar b (scanTrace fee ps left)) := by
  induction ps generalizing left b with
  | nil => simp [terminalScan, scanTrace, scalar, shadowBest]
  | cons p ps ih =>
    cases hw : guardWork left fee with
    | error e => simp [terminalScan, scanTrace, scalar, shadowBest, hw]
    | ok rem =>
      simpa only [List.map_cons, terminalScan, scanTrace, hw, Comp.value_pay, scalar,
        shadowBest, List.foldl_cons, ReportOccurrence.diff] using ih rem (update b p.diff)

private theorem group_value (L R : OccurrenceList (Vec n)) (ell : ℚ) (fee : ℕ)
    (g : Search.Terminal.Group (Search.Terminal.TaggedID L R)) (b : Candidate B)
    (st : TerminalTrace n × ℕ) (acc : Comp (SearchResult B × ℕ))
    (ha : acc.value = PMF.pure (scalar b st.1, st.2)) :
    (terminalGroup L R ell fee acc g).value =
      PMF.pure (scalar b (groupTrace L R ell fee st g).1, (groupTrace L R ell fee st g).2) := by
  obtain ⟨t,left⟩ := st
  rw [terminalGroup, Comp.value_bind, ha, PMF.pure_bind]
  dsimp only
  cases hs : t.stop with
  | some e => simp [scalar, hs, groupTrace]
  | none =>
    cases hw : guardWork left (groupSetup n fee (Search.Terminal.leftIds g).length
        (Search.Terminal.rightIds g).length) with
    | error e =>
      unfold groupSetup at hw
      simp only [groupTrace, scalar, groupSetup, hs, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, hw, costed_value]
    | ok rem =>
      have hscan : (terminalScan fee (reportValues L R ell g) rem (shadowBest b t.processed)).value =
          PMF.pure (scalar (shadowBest b t.processed) (scanTrace fee (groupOccurrences L R ell g) rem)) := by
        simpa only [reportValues, groupOccurrences, List.map_map, Function.comp_def,
          ReportOccurrence.ofPair] using scan_value fee (groupOccurrences L R ell g) rem (shadowBest b t.processed)
      unfold groupSetup at hw
      simp only [scalar, hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hw,
        Comp.value_pay, value_mapC, hscan, PMF.pure_map, groupTrace, groupSetup]
      simp only [shadowBest, List.foldl_append, groupOccurrences, List.length_map]

private theorem groups_value (L R : OccurrenceList (Vec n)) (ell : ℚ) (fee : ℕ)
    (gs : List (Search.Terminal.Group (Search.Terminal.TaggedID L R))) (b : Candidate B)
    (st : TerminalTrace n × ℕ) (acc : Comp (SearchResult B × ℕ))
    (ha : acc.value = PMF.pure (scalar b st.1, st.2)) :
    (gs.foldl (terminalGroup L R ell fee) acc).value =
      PMF.pure (scalar b (gs.foldl (groupTrace L R ell fee) st).1,
        (gs.foldl (groupTrace L R ell fee) st).2) := by
  induction gs generalizing acc st with
  | nil => exact ha
  | cons g gs ih => exact ih _ _ (group_value L R ell fee g b st acc ha)

private theorem terminal_value (fee work : ℕ) (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (b : Candidate B) :
    (terminalWith fee work d z xs ys b).value =
      PMF.pure (scalar b (terminalTrace B fee work d z xs ys)) := by
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  let gs := Search.Terminal.labelGroups L R (label B d.gamma z)
  let start := (1 + xs.length + ys.length) * fee
  unfold terminalWith terminalTrace
  dsimp only
  cases hw : guardWork work ((1 + xs.length + ys.length) * fee) with
  | error e => simp [scalar, shadowBest]
  | ok rem =>
    rw [Comp.value_pay, value_mapC]
    let st : TerminalTrace n × ℕ := (⟨[], none, start⟩, rem)
    let acc := Comp.pure ((⟨b, none⟩ : SearchResult B), rem)
    change (gs.foldl (terminalGroup L R d.ell fee) acc).value.map Prod.fst = _
    rw [groups_value L R d.ell fee gs b st acc (Comp.value_pure _), PMF.pure_map]

private theorem map_answer {α β γ : Type} (f : β → γ) {c : Comp (Answer α)}
    {k : Answer α → Comp β} {j : Answer α → Comp γ}
    (err : ∀ e, (k (.error e)).value.map f = (j (.error e)).value)
    (ok : ∀ a, (k (.ok a)).value.map f = (j (.ok a)).value) :
    (c.bind k).value.map f = (c.bind j).value := by
  simp only [Comp.value_bind, PMF.map_bind]
  congr 1
  funext a
  cases a with
  | error e => exact err e
  | ok a => exact ok a

theorem erase_trial_value (r : Reduction) (ell : ℚ) (b : Candidate B) (m : MinSet B) :
    (trialReports r ell b m).value.map TrialReportResult.erase = (trial r ell b).value := by
  rw [trialReports, value_mapC, PMF.map_comp]
  change (trialObservation r B ell).value.map (fun s => (shadowBest b s.processed, s.visit)) = _
  unfold trialObservation trial
  apply map_answer
  · intro e; simp only [Comp.value_pure, PMF.pure_map, shadowBest, List.foldl_nil]
  intro p
  apply map_answer
  · intro e; simp only [Comp.value_pure, PMF.pure_map, shadowBest, List.foldl_nil]
  intro g
  apply map_answer
  · intro e; simp only [Comp.value_pure, PMF.pure_map, shadowBest, List.foldl_nil]
  intro g'
  apply map_answer
  · intro e; simp only [Comp.value_pure, PMF.pure_map, shadowBest, List.foldl_nil]
  rintro ⟨d, z⟩
  apply map_answer
  · intro e; simp only [Comp.value_pure, PMF.pure_map, shadowBest, List.foldl_nil]
  intro xs
  apply map_answer
  · intro e; simp only [Comp.value_pure, PMF.pure_map, shadowBest, List.foldl_nil]
  intro ys
  simp only [costed_value, PMF.pure_map, value_mapC, terminal, terminal_value]
  rfl

private theorem scales_erase (r : Reduction) (xs : List ℚ) (new : Comp (BasicReportResult B))
    (old : Comp (BasicResult B)) (h : new.value.map BasicReportResult.erase = old.value) :
    (xs.foldl (reportScaleStep r) new).value.map BasicReportResult.erase =
      (xs.foldl (scaleStep r) old).value := by
  induction xs generalizing new old with
  | nil => exact h
  | cons ell xs ih =>
    apply ih
    rw [reportScaleStep, scaleStep, Comp.value_bind, Comp.value_bind, PMF.map_bind, ← h, PMF.bind_map]
    congr 1
    funext prev
    simp only [Function.comp_apply, Comp.value_pay, value_mapC, PMF.map_comp]
    change _ = (trial r ell prev.best).value.map (fun x => (⟨x.1, x.2 :: prev.visits⟩ : BasicResult B))
    rw [← erase_trial_value r ell prev.best prev.minima, PMF.map_comp]
    rfl

theorem erase_basicFrom_value (r : Reduction) (B : RationalBasis n) (hb : ValidInput B) (m : MinSet B) :
    (basicReportsFrom r B hb m).value.map BasicReportResult.erase = (basic r B hb).value := by
  apply scales_erase r (scaleGrid B hb.1)
  simp only [Comp.value_pure, PMF.pure_map, BasicReportResult.erase]

theorem erase_basic_value (r : Reduction) (B : RationalBasis n) (hb : ValidInput B) :
    (basicReports r B hb).value.map BasicReportResult.erase = (basic r B hb).value := by
  unfold basicReports
  exact erase_basicFrom_value r B hb _

def BasicReportResult.observed (s : BasicReportResult B) := (s.visits, s.reports)

private theorem step_observed (r : Reduction) (ell : ℚ) (acc : Comp (BasicReportResult B)) :
    (reportScaleStep r acc ell).value.map BasicReportResult.observed =
      (acc.value.map BasicReportResult.observed).bind fun prev =>
        (trialObservation r B ell).value.map fun obs =>
          (obs.visit :: prev.1, prev.2 ∪ reportSet B obs.processed) := by
  simp only [reportScaleStep, Comp.value_bind, PMF.map_bind, Comp.value_pay, value_mapC,
    trialReports, PMF.map_comp, PMF.bind_map]
  rfl

private theorem scales_observed (r : Reduction) (xs : List ℚ) (a a' : Comp (BasicReportResult B))
    (h : a.value.map BasicReportResult.observed = a'.value.map BasicReportResult.observed) :
    (xs.foldl (reportScaleStep r) a).value.map BasicReportResult.observed =
      (xs.foldl (reportScaleStep r) a').value.map BasicReportResult.observed := by
  induction xs generalizing a a' with
  | nil => exact h
  | cons ell xs ih =>
    apply ih
    rw [step_observed, step_observed, h]

/-- All visit tags and the whole new report set have a common joint law for
any incoming collector, including collectors carrying reports from prior rounds. -/
theorem basic_report_marginal (r : Reduction) (B : RationalBasis n) (hb : ValidInput B)
    (m m' : MinSet B) :
    (basicReportsFrom r B hb m).value.map BasicReportResult.observed =
      (basicReportsFrom r B hb m').value.map BasicReportResult.observed := by
  unfold basicReportsFrom
  apply scales_observed
  simp only [Comp.value_pure, PMF.pure_map, BasicReportResult.observed]

end LinftySVP.Layered.Enumeration
