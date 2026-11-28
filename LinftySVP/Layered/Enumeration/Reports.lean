import LinftySVP.Layered.Enumeration.Model

/-! Prefixes of the actual guarded traversal and the exact collector invariant. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm LinftySVP.Layered.Main LinftySVP.Layered.Main.Model Moments
open Implementation (rationalInfNorm)
open scoped Classical

variable {n : ℕ} {B : RationalBasis n}

/-- An interrupted trace is a prefix. A completed trace is the whole stream. -/
def TerminalTrace.PrefixOf (t : TerminalTrace n) (ps : List (ReportOccurrence n)) : Prop :=
  t.processed <+: ps ∧ (t.stop = none → t.processed = ps)

theorem scanTrace_prefix (fee : ℕ) (ps : List (ReportOccurrence n)) (left : ℕ) :
    (scanTrace fee ps left).PrefixOf ps := by
  induction ps generalizing left with
  | nil => simp [TerminalTrace.PrefixOf, scanTrace]
  | cons p ps ih =>
    cases h : guardWork left fee with
    | error e => simp [TerminalTrace.PrefixOf, scanTrace, h]
    | ok rem =>
      obtain ⟨hp, he⟩ := ih rem
      simp only [TerminalTrace.PrefixOf, scanTrace, h, List.cons_prefix_cons, true_and,
        List.cons.injEq]
      exact ⟨hp, he⟩

private theorem groupTrace_prefix (L R : OccurrenceList (Vec n)) (ell : ℚ) (fee : ℕ)
    (st : TerminalTrace n × ℕ) (g : Search.Terminal.Group (Search.Terminal.TaggedID L R))
    (before : List (ReportOccurrence n)) (h : st.1.PrefixOf before) :
    (groupTrace L R ell fee st g).1.PrefixOf (before ++ groupOccurrences L R ell g) := by
  obtain ⟨t,left⟩ := st
  obtain ⟨hp, he⟩ := h
  cases hs : t.stop with
  | some e =>
    simpa [groupTrace, hs, TerminalTrace.PrefixOf] using
      (List.prefix_append_of_prefix (l₃ := groupOccurrences L R ell g) hp)
  | none =>
    have ht : t.processed = before := he hs
    let setup := groupSetup n fee (Search.Terminal.leftIds g).length (Search.Terminal.rightIds g).length
    cases hw : guardWork left setup with
    | error e =>
      dsimp only [setup] at hw
      simp [groupTrace, hs, hw, ht, TerminalTrace.PrefixOf]
    | ok rem =>
      dsimp only [setup] at hw
      have hscan := scanTrace_prefix fee (groupOccurrences L R ell g) rem
      simpa [groupTrace, hs, hw, ht, TerminalTrace.PrefixOf] using hscan

private theorem groups_prefix (L R : OccurrenceList (Vec n)) (ell : ℚ) (fee : ℕ)
    (gs : List (Search.Terminal.Group (Search.Terminal.TaggedID L R))) (st : TerminalTrace n × ℕ)
    (before : List (ReportOccurrence n)) (h : st.1.PrefixOf before) :
    (gs.foldl (groupTrace L R ell fee) st).1.PrefixOf (before ++ gs.flatMap (groupOccurrences L R ell)) := by
  induction gs generalizing st before with
  | nil => simpa using h
  | cons g gs ih =>
    simpa only [List.foldl_cons, List.flatMap_cons, List.append_assoc] using
      ih _ _ (groupTrace_prefix L R ell fee st g before h)

/-- Each entry retains the two original IDs, even when values coincide. -/
def scheduledReports (B : RationalBasis n) (d : GridData n) (z : Vec n) (xs ys : List (Vec n)) :
    List (ReportOccurrence n) :=
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  (Search.Terminal.reports L R (label B d.gamma z) (inside d.ell) (Search.Terminal.threshold n)).map
    (ReportOccurrence.ofPair L R)

theorem terminalTrace_prefix (B : RationalBasis n) (fee work : ℕ) (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) :
    (terminalTrace B fee work d z xs ys).PrefixOf (scheduledReports B d z xs ys) := by
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  let start := (1 + xs.length + ys.length) * fee
  cases hw : guardWork work start with
  | error e =>
    dsimp only [start] at hw
    simp [terminalTrace, hw, TerminalTrace.PrefixOf]
  | ok rem =>
    dsimp only [start] at hw
    have hf := groups_prefix L R d.ell fee (Search.Terminal.labelGroups L R (label B d.gamma z))
      (⟨[], none, start⟩, rem) [] (by simp [TerminalTrace.PrefixOf])
    have order : scheduledReports B d z xs ys =
        (Search.Terminal.labelGroups L R (label B d.gamma z)).flatMap (groupOccurrences L R d.ell) := by
      unfold scheduledReports Search.Terminal.reports
      rw [List.map_flatMap]
      rfl
    rw [order]
    simpa only [terminalTrace, hw, List.nil_append] using hf

private theorem checked_value {w : Vec n} {c : Candidate B} (h : checked B w = some c) :
    c.val = w := by
  simp only [checked] at h
  split at h
  · cases h
    rfl
  · contradiction

theorem mem_reportSet_checked (ps : List (ReportOccurrence n)) (w : Vec n) :
    w ∈ reportSet B ps ↔ ∃ p ∈ ps, ∃ c : Candidate B, checked B p.diff = some c ∧ c.val = w := by
  simp only [reportSet, List.mem_toFinset, List.mem_map, verified, List.mem_filterMap]
  constructor
  · rintro ⟨c, ⟨p, hp, hc⟩, hw⟩
    exact ⟨p, hp, c, hc, hw⟩
  · rintro ⟨p, hp, c, hc, hw⟩
    exact ⟨c, ⟨p, hp, hc⟩, hw⟩

theorem mem_reportSet_iff (hb : ValidInput B) (ps : List (ReportOccurrence n)) (w : Vec n) :
    w ∈ reportSet B ps ↔ (∃ p ∈ ps, p.diff = w) ∧ w ∈ lattice B ∧ w ≠ 0 := by
  rw [mem_reportSet_checked]
  constructor
  · rintro ⟨p, hp, c, hc, rfl⟩
    exact ⟨⟨p, hp, (checked_value hc).symm⟩, c.property⟩
  · rintro ⟨⟨p, hp, he⟩, hlegal⟩
    let c : Candidate B := ⟨w, hlegal⟩
    exact ⟨p, hp, c, he ▸ checked_candidate B hb c, rfl⟩

theorem MinSet.seed_exact (b : Candidate B) : (MinSet.seed b).Exact {b.val} := by
  simp [MinSet.Exact, MinSet.seed]

theorem MinSet.add_exact (m : MinSet B) (c : Candidate B) (pool : Finset (Vec n))
    (h : m.Exact pool) : (m.add c).Exact (insert c.val pool) := by
  rcases lt_trichotomy (rationalInfNorm c.val) m.rho with lt | eq | gt
  · rw [MinSet.add, ite_eq_left lt]
    constructor
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact le_rfl
      · exact lt.le.trans (h.1 w hw)
    · intro w
      simp only [MinSet.seed, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro rfl
        exact ⟨Or.inl rfl, rfl⟩
      · rintro ⟨he | hw, hn⟩
        · exact he
        · exact ((lt.trans_le (h.1 w hw)).ne hn.symm).elim
  · rw [MinSet.add, ite_eq_right eq.not_lt, dite_eq_left eq]
    constructor
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact eq.ge
      · exact h.1 w hw
    · intro w
      simp only [Finset.mem_insert, h.2 w]
      constructor
      · rintro (rfl | ⟨hw, hn⟩)
        · exact ⟨Or.inl rfl, eq⟩
        · exact ⟨Or.inr hw, hn⟩
      · rintro ⟨hw | hw, hn⟩
        · exact Or.inl hw
        · exact Or.inr ⟨hw, hn⟩
  · rw [MinSet.add, ite_eq_right gt.not_gt, dite_eq_right gt.ne']
    constructor
    · intro w hw
      exact (Finset.mem_insert.mp hw).elim (fun he => he ▸ gt.le) (h.1 w)
    · intro w
      rw [h.2 w, Finset.mem_insert]
      constructor
      · exact fun ⟨hw, hn⟩ => ⟨Or.inr hw, hn⟩
      · rintro ⟨rfl | hw, hn⟩
        · exact (gt.ne' hn).elim
        · exact ⟨hw, hn⟩

private theorem fold_candidates_exact (cs : List (Candidate B)) (m : MinSet B)
    (pool : Finset (Vec n)) (h : m.Exact pool) :
    (cs.foldl MinSet.add m).Exact (pool ∪ (cs.map Subtype.val).toFinset) := by
  induction cs generalizing m pool with
  | nil => simpa using h
  | cons c cs ih =>
    simpa only [List.foldl_cons, List.map_cons, List.toFinset_cons, Finset.union_insert,
      Finset.insert_union] using ih _ _ (m.add_exact c pool h)

theorem collectReports_exact (m : MinSet B) (pool : Finset (Vec n))
    (h : m.Exact pool) (ps : List (ReportOccurrence n)) :
    (collectReports m ps).Exact (pool ∪ reportSet B ps) :=
  fold_candidates_exact (verified B ps) m pool h

/-- A genuine shortest vector in the pool is retained, including ties and
later interruptions. This works with any previous collector satisfying Exact. -/
theorem MinSet.shortest_mem (m : MinSet B) {pool : Finset (Vec n)} (h : m.Exact pool)
    {v : Vec n} (hv : IsShortestInfinity B v) (hp : v ∈ pool) : v ∈ m.S := by
  obtain ⟨w, hw⟩ := m.nonempty
  have hmin := hv.2.2 w (m.legal w hw).1 (m.legal w hw).2
  rw [← Implementation.rationalInfNorm_cast v, ← Implementation.rationalInfNorm_cast w] at hmin
  have hle : rationalInfNorm v ≤ rationalInfNorm w := by exact_mod_cast hmin
  exact (h.2 v).2 ⟨hp, le_antisymm (hle.trans_eq (m.atRadius w hw)) (h.1 v hp)⟩

private theorem scales_exact (r : Reduction) (hb : ValidInput B) (pool : Finset (Vec n))
    (scales : List ℚ) (acc : Comp (BasicReportResult B))
    (h : ∀ s ∈ acc.value.support, s.minima.Exact (pool ∪ s.reports) ∧
      ∀ w ∈ s.reports, w ∈ lattice B ∧ w ≠ 0) :
    ∀ s ∈ (scales.foldl (reportScaleStep r) acc).value.support,
      s.minima.Exact (pool ∪ s.reports) ∧ ∀ w ∈ s.reports, w ∈ lattice B ∧ w ≠ 0 := by
  induction scales generalizing acc with
  | nil => exact h
  | cons ell scales ih =>
    apply ih
    intro s hs
    rw [reportScaleStep, Comp.value_bind] at hs
    obtain ⟨prev, hp, hs⟩ := (PMF.mem_support_bind_iff ..).mp hs
    rw [Comp.value_pay, value_mapC] at hs
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    rw [trialReports, value_mapC] at ht
    obtain ⟨obs, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    obtain ⟨he, hl⟩ := h prev hp
    constructor
    · simpa only [BasicReportResult.push, TrialObservation.finish, Finset.union_assoc] using
        collectReports_exact prev.minima _ he obs.processed
    · intro w hw
      exact (Finset.mem_union.mp hw).elim (hl w) (fun hw => ((mem_reportSet_iff hb _ w).mp hw).2)

theorem basicReportsFrom_exact (r : Reduction) (hb : ValidInput B) (m : MinSet B)
    (pool : Finset (Vec n)) (h : m.Exact pool) :
    ∀ s ∈ (basicReportsFrom r B hb m).value.support, s.minima.Exact (pool ∪ s.reports) ∧
      ∀ w ∈ s.reports, w ∈ lattice B ∧ w ≠ 0 := by
  apply scales_exact r hb
  intro s hs
  simp only [Comp.value_pure, PMF.mem_support_pure_iff] at hs
  subst s
  simpa using h

end LinftySVP.Layered.Enumeration
