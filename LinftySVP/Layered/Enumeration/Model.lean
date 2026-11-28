import LinftySVP.Layered.Main.Model
import LinftySVP.Implementation.Arithmetic

/-! The enumeration experiment. Each guarded terminal callback carries its two
occurrence identities. Its three consumers are the strict incumbent, the set of
verified reports for this run, and a persistent collector of tied minima. The
search budget and the counted search operations use the frozen schedule. -/

noncomputable section

namespace LinftySVP.Layered.Enumeration

open Algorithm LinftySVP.Layered.Main LinftySVP.Layered.Main.Model Moments
open Implementation (rationalInfNorm)
open scoped Classical

variable {n : ℕ} {B : RationalBasis n}

/-- A collector can also enter a run with the minima retained from earlier runs. -/
structure MinSet {n : ℕ} (B : RationalBasis n) where
  rho : ℚ
  S : Finset (Vec n)
  nonempty : S.Nonempty
  legal : ∀ w ∈ S, w ∈ lattice B ∧ w ≠ 0
  atRadius : ∀ w ∈ S, rationalInfNorm w = rho

def MinSet.seed (b : Candidate B) : MinSet B where
  rho := rationalInfNorm b.val
  S := {b.val}
  nonempty := Finset.singleton_nonempty _
  legal _w hw := (Finset.mem_singleton.mp hw) ▸ b.property
  atRadius _w hw := congrArg rationalInfNorm (Finset.mem_singleton.mp hw)

def MinSet.add (m : MinSet B) (c : Candidate B) : MinSet B :=
  if rationalInfNorm c.val < m.rho then .seed c
  else if he : rationalInfNorm c.val = m.rho then
    { rho := m.rho, S := insert c.val m.S, nonempty := ⟨_, Finset.mem_insert_self ..⟩
      legal := fun w hw => (Finset.mem_insert.mp hw).elim (fun h => h ▸ c.property) (m.legal w)
      atRadius := fun w hw => (Finset.mem_insert.mp hw).elim (fun h => h ▸ he) (m.atRadius w) }
  else m

/-- The pool consists of the seed and all verified reports seen so far. -/
def MinSet.Exact (m : MinSet B) (pool : Finset (Vec n)) : Prop :=
  (∀ w ∈ pool, m.rho ≤ rationalInfNorm w) ∧
    ∀ w, w ∈ m.S ↔ w ∈ pool ∧ rationalInfNorm w = m.rho

structure ReportOccurrence (n : ℕ) where
  leftID : ℕ
  rightID : ℕ
  left : Vec n
  right : Vec n

def ReportOccurrence.ofPair (L R : OccurrenceList (Vec n)) (ij : L.ID × R.ID) :
    ReportOccurrence n := ⟨ij.1.val, ij.2.val, L.value ij.1, R.value ij.2⟩

def ReportOccurrence.diff (p : ReportOccurrence n) : Vec n := p.left - p.right

def verified (B : RationalBasis n) (ps : List (ReportOccurrence n)) : List (Candidate B) :=
  ps.filterMap fun p => checked B p.diff

def reportSet (B : RationalBasis n) (ps : List (ReportOccurrence n)) : Finset (Vec n) :=
  ((verified B ps).map Subtype.val).toFinset

def collectReports (m : MinSet B) (ps : List (ReportOccurrence n)) : MinSet B :=
  (verified B ps).foldl MinSet.add m

def shadowBest (b : Candidate B) (ps : List (ReportOccurrence n)) : Candidate B :=
  ps.foldl (fun best p => update best p.diff) b

/-- Chronological occurrences and the cost of the underlying terminal search. -/
structure TerminalTrace (n : ℕ) where
  processed : List (ReportOccurrence n)
  stop : Option Stop
  ops : ℕ

def scanTrace (fee : ℕ) : List (ReportOccurrence n) → ℕ → TerminalTrace n
  | [], _ => ⟨[], none, 3⟩
  | p :: ps, left =>
    match guardWork left fee with
    | .error e => ⟨[], some e, 2 * fee + 3⟩
    | .ok rest =>
      let t := scanTrace fee ps rest
      ⟨p :: t.processed, t.stop, 2 * fee + t.ops⟩

def groupOccurrences (L R : OccurrenceList (Vec n)) (ell : ℚ)
    (g : Search.Terminal.Group (Search.Terminal.TaggedID L R)) : List (ReportOccurrence n) :=
  (Search.Terminal.groupReports L R (inside ell) (Search.Terminal.threshold n) g).map
    (ReportOccurrence.ofPair L R)

def groupSetup (n fee l r : ℕ) : ℕ :=
  (if l + r ≤ Search.Terminal.threshold n then 1 + l*r else 1 + 2^n + l + r) * fee

def groupTrace (L R : OccurrenceList (Vec n)) (ell : ℚ) (fee : ℕ)
    (st : TerminalTrace n × ℕ) (g : Search.Terminal.Group (Search.Terminal.TaggedID L R)) :
    TerminalTrace n × ℕ :=
  let (t,left) := st
  if t.stop.isSome then st else
    let setup := groupSetup n fee (Search.Terminal.leftIds g).length (Search.Terminal.rightIds g).length
    match guardWork left setup with
    | .error e => (⟨t.processed, some e, t.ops + 3⟩, 0)
    | .ok rem =>
      let ps := groupOccurrences L R ell g
      let s := scanTrace fee ps rem
      (⟨t.processed ++ s.processed, s.stop, t.ops + setup + s.ops⟩, rem - ps.length * fee)

def terminalTrace (B : RationalBasis n) (fee work : ℕ) (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) : TerminalTrace n :=
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  let start := (1 + xs.length + ys.length) * fee
  match guardWork work start with
  | .error e => ⟨[], some e, 3⟩
  | .ok rem =>
    let groups := Search.Terminal.labelGroups L R (label B d.gamma z)
    (groups.foldl (groupTrace L R d.ell fee) (⟨[], none, start⟩, rem)).1

/-- The occurrence IDs refer to the two lists in this same visit. -/
structure TrialObservation (n : ℕ) where
  visit : Visit n
  processed : List (ReportOccurrence n)

/-- Each bind draws from the original experiment, including a fresh second tree
at the same root. A terminal stop keeps its paid prefix. -/
def trialObservation (r : Reduction) (B : RationalBasis n) (ell : ℚ) : Comp (TrialObservation n) :=
  let start : Visit n := {ell := ell}
  let stop := fun (a : Visit n) (e : Stop) =>
    Comp.pure (⟨{a with stop := some e}, []⟩ : TrialObservation n)
  (primeSearch B ell).bind fun
    | .error e => stop start e
    | .ok p => (gamma B p).bind fun
      | .error e => stop {start with tested := some p} e
      | .ok g =>
        let drawn := {start with tested := some p, draw := some g}
        (preprocess r (inputSize B) ell g).bind fun
          | .error e => stop drawn e
          | .ok g' => (root B g' ell).bind fun
            | .error e => stop drawn e
            | .ok (d,z) =>
              let rooted := {drawn with rooted := some (d,z)}
              (build (inputSize B) d (treeDepth n) z).bind fun
                | .error e => stop rooted e
                | .ok xs => (build (inputSize B) d (treeDepth n) z).bind fun
                  | .error e => stop rooted e
                  | .ok ys =>
                    let t := terminalTrace B (overhead n (inputSize B)) (Wcap n (inputSize B)) d z xs ys
                    costed t.ops ⟨{rooted with stop := t.stop, trees := some (xs,ys)}, t.processed⟩

structure TrialReportResult {n : ℕ} (B : RationalBasis n) where
  best : Candidate B
  visit : Visit n
  processed : List (ReportOccurrence n)
  reports : Finset (Vec n)
  minima : MinSet B

def TrialObservation.finish (s : TrialObservation n) (b : Candidate B) (m : MinSet B) :
    TrialReportResult B :=
  ⟨shadowBest b s.processed, s.visit, s.processed, reportSet B s.processed, collectReports m s.processed⟩

def trialReports (r : Reduction) (ell : ℚ) (b : Candidate B) (m : MinSet B) :
    Comp (TrialReportResult B) := mapC (fun s => s.finish b m) (trialObservation r B ell)

def TrialReportResult.erase (s : TrialReportResult B) : Candidate B × Visit n := (s.best, s.visit)

structure BasicReportResult {n : ℕ} (B : RationalBasis n) where
  best : Candidate B
  visits : List (Visit n)
  reports : Finset (Vec n)
  minima : MinSet B

def BasicReportResult.erase (s : BasicReportResult B) : BasicResult B := ⟨s.best, s.visits⟩

def BasicReportResult.push (s : BasicReportResult B) (t : TrialReportResult B) : BasicReportResult B :=
  ⟨t.best, t.visit :: s.visits, s.reports ∪ t.reports, t.minima⟩

def reportScaleStep (r : Reduction) (acc : Comp (BasicReportResult B)) (ell : ℚ) :
    Comp (BasicReportResult B) :=
  acc.bind fun st => Comp.pay (packetGlue n (inputSize B))
    (mapC st.push (trialReports r ell st.best st.minima))

/-- A fresh basic run with a possibly persistent collector. The seed only
initializes the strict incumbent and the caller's chosen collector. -/
def basicReportsFrom (r : Reduction) (B : RationalBasis n) (hb : ValidInput B) (m : MinSet B) :
    Comp (BasicReportResult B) :=
  (scaleGrid B hb.1).foldl (reportScaleStep r) (Comp.pure ⟨initial B hb, [], ∅, m⟩)

def basicReports (r : Reduction) (B : RationalBasis n) (hb : ValidInput B) : Comp (BasicReportResult B) :=
  basicReportsFrom r B hb (MinSet.seed (initial B hb))

def reported (B : RationalBasis n) (v : Vec n) : Set (BasicReportResult B) := {s | v ∈ s.reports}

end LinftySVP.Layered.Enumeration
