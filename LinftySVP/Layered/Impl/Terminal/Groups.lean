import LinftySVP.Layered.Impl.Terminal.Scan

/-! A deterministic fold for the complete counted terminal law. The state keeps
the ordered scan's incumbent, remaining work and elapsed operations separately. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Model Moments
open Search.Terminal

abbrev RunState {n : ℕ} (B : RationalBasis n) := (SearchResult B × ℕ) × ℕ

def setup (n fee H l r : ℕ) :=
  (if l+r ≤ H then 1+l*r else 1+2^n+l+r) * fee

def visit {n : ℕ} {B : RationalBasis n} (fee setupOps : ℕ) (ps : List (Vec n × Vec n))
    (st : RunState B) : RunState B :=
  let ((v,left),ticks) := st
  if v.stop.isSome then st
  else if setupOps ≤ left then
    let rem := left-setupOps
    let done := admitted fee ps.length rem
    ((prefixResult ps done v.best, rem-ps.length*fee),ticks+(setupOps+scanCharge fee ps.length done))
  else ((⟨v.best,some .work⟩,0),ticks+3)

def groupPairs {n : ℕ} (L R : OccurrenceList (Vec n)) (ell : ℚ) (H : ℕ)
    (g : Search.Terminal.Group (TaggedID L R)) :=
  (groupReports L R (inside ell) H g).map fun ij => (L.value ij.1, R.value ij.2)

def runGroup {n : ℕ} {B : RationalBasis n} (L R : OccurrenceList (Vec n))
    (ell : ℚ) (fee H : ℕ) (st : RunState B) (g : Search.Terminal.Group (TaggedID L R)) : RunState B :=
  visit fee (setup n fee H (leftIds g).length (rightIds g).length) (groupPairs L R ell H g) st

def groupedRun {n : ℕ} {B : RationalBasis n} (fee work : ℕ) (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (best : Candidate B) : SearchResult B × ℕ :=
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  let start := (1+xs.length+ys.length)*fee
  if start ≤ work then
    let groups := labelGroups L R (label B d.gamma z)
    let s := groups.foldl (runGroup L R d.ell fee (threshold n)) ((⟨best,none⟩,work-start),0)
    (s.1.1,start+s.2)
  else (⟨best,some .work⟩,3)

theorem map_costed {α β : Type*} (f : α → β) (k : ℕ) (x : α) :
    mapC f (costed k x) = costed k (f x) := by
  simp [mapC,costed]

private theorem costed_zero {α : Type*} (x : α) : costed 0 x = Comp.pure x := by
  exact congrArg Comp.mk (Comp.dist_pay_pure 0 x)

private def modelVisit {n : ℕ} {B : RationalBasis n} (fee setupOps : ℕ)
    (ps : List (Vec n × Vec n)) (v : SearchResult B) (left : ℕ) : Comp (SearchResult B × ℕ) :=
  if v.stop.isSome then Comp.pure (v,left) else
    match guardWork left setupOps with
    | .error e => costed 3 (⟨v.best,some e⟩,0)
    | .ok rem => Comp.pay setupOps (mapC (fun out => (out,rem-ps.length*fee))
        (terminalScan fee ps rem v.best))

private theorem visit_eq {n : ℕ} {B : RationalBasis n} (fee setupOps : ℕ)
    (ps : List (Vec n × Vec n)) (st : RunState B) :
    (costed st.2 st.1).bind (fun s => modelVisit fee setupOps ps s.1 s.2) =
      costed (visit fee setupOps ps st).2 (visit fee setupOps ps st).1 := by
  rcases st with ⟨⟨v,left⟩,ticks⟩
  simp only [costed, Comp.pay_pure_bind, modelVisit, visit, guardWork_def]
  split
  · rfl
  · by_cases h : setupOps ≤ left
    · simp only [ite_eq_left h,terminalScan_eq,mapC,costed,Comp.pay_pure_bind,Comp.pay_pay]
    · simp only [ite_eq_right h,Comp.pay_pay]

private theorem fold_eq {α : Type} {n : ℕ} {B : RationalBasis n}
    (fee : ℕ) (charge : α → ℕ) (pairs : α → List (Vec n × Vec n)) (gs : List α) (st : RunState B) :
    gs.foldl (fun acc g => acc.bind (fun s => modelVisit fee (charge g) (pairs g) s.1 s.2))
      (costed st.2 st.1) =
    let t := gs.foldl (fun s g => visit fee (charge g) (pairs g) s) st
    costed t.2 t.1 := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih => simpa only [List.foldl_cons,visit_eq] using ih (visit fee (charge g) (pairs g) st)

/-- Equality of the counted computations, including start/group guard failures. -/
theorem terminalWith_eq {n : ℕ} {B : RationalBasis n} (fee work : ℕ) (d : GridData n)
    (z : Vec n) (xs ys : List (Vec n)) (best : Candidate B) :
    let t := groupedRun fee work d z xs ys best
    terminalWith fee work d z xs ys best = costed t.2 t.1 := by
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  let H := threshold n
  let groups := labelGroups L R (label B d.gamma z)
  let start := (1+xs.length+ys.length)*fee
  let charges := fun g : Search.Terminal.Group (TaggedID L R) => setup n fee H (leftIds g).length (rightIds g).length
  let pairs := groupPairs L R d.ell H
  unfold groupedRun terminalWith
  dsimp only
  rw [guardWork_def]
  by_cases hs : start ≤ work
  · simp only [ite_eq_left (show (1+xs.length+ys.length)*fee ≤ work from hs)]
    let init : RunState B := ((⟨best,none⟩,work-start),0)
    let st := groups.foldl (runGroup L R d.ell fee H) init
    have fold := fold_eq fee charges pairs groups init
    have lengthEq (g : Search.Terminal.Group (TaggedID L R)) :
        (pairs g).length = (groupReports L R (inside d.ell) H g).length := List.length_map ..
    change groups.foldl _ (costed 0 init.1) = costed st.2 st.1 at fold
    rw [costed_zero] at fold
    simp only [modelVisit,lengthEq] at fold
    change Comp.pay start (mapC Prod.fst _) = costed (start+st.2) st.1.1
    calc
      _ = Comp.pay start (mapC Prod.fst (costed st.2 st.1)) := congrArg (fun c => Comp.pay start (mapC Prod.fst c)) fold
      _ = _ := by rw [map_costed]; exact Comp.pay_pay ..
  · simp [show ¬ (1+xs.length+ys.length)*fee ≤ work from hs]

end LinftySVP.Layered.Main.Impl.Terminal
