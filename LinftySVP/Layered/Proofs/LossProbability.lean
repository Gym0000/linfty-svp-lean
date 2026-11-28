import LinftySVP.Layered.Proofs.QuotientUniform

/-! Probability bounds on the value law of the counted scale loop. -/

noncomputable section
namespace LinftySVP.Layered.Main

open Algorithm Model
open scoped Classical ENNReal

namespace LossProbability

theorem measure_le_one {α : Type*} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E ≤ 1 := by
  calc
    _ ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := (p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)

theorem measure_le_of_toReal_le {α : Type*} (p : PMF α) (E : Set α) {e : ℝ≥0∞}
    (he : e ≠ ⊤) (h : (p.toOuterMeasure E).toReal ≤ e.toReal) :
    p.toOuterMeasure E ≤ e :=
  (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (by simp) (measure_le_one p E)) he).mp h

theorem bind_le {α β : Type*} (p : PMF α) (f : α → PMF β) (E : Set β) (e : ℝ≥0∞)
    (h : ∀ x ∈ p.support, (f x).toOuterMeasure E ≤ e) :
    (p.bind f).toOuterMeasure E ≤ e := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * e := by
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases hx : x ∈ p.support
      · exact mul_le_mul_of_nonneg_left (h x hx) (zero_le)
      · rw [PMF.mem_support_iff, not_ne_iff] at hx
        simp [hx]
    _ = e := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem comp_bind_le {α β : Type*} (c : Comp α) (f : α → Comp β) (E : Set β) (e : ℝ≥0∞)
    (h : ∀ x ∈ c.value.support, (f x).value.toOuterMeasure E ≤ e) :
    (c.bind f).value.toOuterMeasure E ≤ e := by
  rw [Comp.value_bind]
  exact bind_le _ _ _ _ h

theorem answer_bind_le {α β : Type} {c : Comp (Answer α)} {f : Answer α → Comp β}
    {E : Set β} {e : ℝ≥0∞}
    (onError : ∀ i, .error i ∈ c.value.support → (f (.error i)).value.toOuterMeasure E ≤ e)
    (onOk : ∀ x, .ok x ∈ c.value.support → (f (.ok x)).value.toOuterMeasure E ≤ e) :
    (c.bind f).value.toOuterMeasure E ≤ e :=
  comp_bind_le _ _ _ _ (fun
    | .error i, hi => onError i hi
    | .ok x, hx => onOk x hx)

theorem measure_eq_zero {α : Type*} {p : PMF α} {E : Set α}
    (h : ∀ x ∈ p.support, x ∉ E) : p.toOuterMeasure E = 0 :=
  (p.toOuterMeasure_apply_eq_zero_iff _).mpr (Set.disjoint_left.mpr h)

theorem measure_le_add_of_comp_bind {α β : Type*} (c : Comp α) (f : α → Comp β)
    (E : Set α) (F : Set β) (e d : ℝ≥0∞)
    (hE : c.value.toOuterMeasure E ≤ e)
    (hF : ∀ x ∈ c.value.support, x ∉ E → (f x).value.toOuterMeasure F ≤ d) :
    (c.bind f).value.toOuterMeasure F ≤ e + d :=
  Comp.failure_bind c f E F e d hE hF

private theorem uniform_value_fin (m s : ℕ) (hm : 0 < m) :
    (uniform m s).value = (Random.boundedUniform m s).map
      (fun o => match o with | none => .error .random | some b => .ok b.val) := by
  rw [uniform, value_mapC, Pilot.CoordinateDraw.model_value _ _ hm, PMF.map_comp]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some b => simp [Pilot.CoordinateDraw.tag, b.isLt]

private theorem atom_le (m s : ℕ) (hm : 0 < m) (b : Fin m) :
    Random.boundedUniform m s (some b) ≤ (m : ℝ≥0∞)⁻¹ := by
  apply (ENNReal.toReal_le_toReal ((Random.boundedUniform m s).apply_ne_top (some b))
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hm.ne'))).mp
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [Random.boundedUniform, FasterSVP.GDD26.cappedReject_some_mass m _ s hm
    (FasterSVP.GDD26.rejection_bit_range m hm).1 b]
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ ENNReal.toReal_nonneg)

def okEvent {α : Type} (E : Set α) : Set (Answer α) :=
  {a | ∃ x ∈ E, a = .ok x}

@[simp] theorem ok_mem_okEvent {α : Type} {x : α} {E : Set α} :
    Except.ok x ∈ okEvent E ↔ x ∈ E := by simp [okEvent]

@[simp] theorem error_not_mem_okEvent {α : Type} {i : Stop} {E : Set α} :
    Except.error i ∉ okEvent E := by simp [okEvent]

theorem uniform_event_le (m s : ℕ) (hm : 0 < m) (E : Set ℕ) :
    (uniform m s).value.toOuterMeasure (okEvent E) ≤ (idealIndex m).toOuterMeasure E := by
  rw [uniform_value_fin _ _ hm, idealIndex_eq_map_fin hm, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype,
    Fintype.sum_option]
  simp only [Set.indicator_apply, Set.mem_preimage, error_not_mem_okEvent, ite_false, zero_add]
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  apply Finset.sum_le_sum
  intro b _
  rw [ok_mem_okEvent, Grid.uniformPMF_apply, Fintype.card_fin]
  split_ifs
  · exact atom_le _ _ hm b
  · exact le_rfl

theorem uniform_no_basis (m s : ℕ) :
    Except.error .basis ∉ (uniform m s).value.support := by
  rw [uniform, value_mapC]
  rintro h
  obtain ⟨x, _, hx⟩ := (PMF.mem_support_map_iff ..).mp h
  split at hx <;> cases hx

theorem drawn_event_le {β : Type} (m s fee : ℕ) (hm : 0 < m)
    (f : ℕ → β) (E : Set β) :
    (andThen (uniform m s) (fun x => costed fee (.ok (f x)))).value.toOuterMeasure (okEvent E) ≤
      (idealIndex m).toOuterMeasure (f ⁻¹' E) := by
  refine le_trans ?_ (uniform_event_le m s hm (f ⁻¹' E))
  rw [andThen, Comp.value_bind, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  apply ENNReal.tsum_le_tsum
  rintro (i | x)
  · simp [PMF.toOuterMeasure_pure_apply, Set.indicator_apply]
  · by_cases hx : f x ∈ E <;>
      simp [costed_value, PMF.toOuterMeasure_pure_apply, Set.indicator_apply, hx]

theorem shift_event_le {n : ℕ} (d : GridData n) (S : ℕ) (E : Set (Vec n)) :
    (shift S d).value.toOuterMeasure (okEvent E) ≤ (idealShift d).toOuterMeasure E := by
  have hfold (l : List ℚ) (a : ℕ) (ha : 0 < a) :
      0 < l.foldl (fun a q => Nat.lcm a q.den) a := by
    induction l generalizing a with
    | nil => exact ha
    | cons q l ih => exact ih _ (Nat.lcm_pos ha q.den_pos)
  unfold shift idealShift
  rw [PMF.toOuterMeasure_map_apply]
  have hm : 0 < period d ^ n := pow_pos (hfold _ 1 Nat.one_pos) n
  exact drawn_event_le (period d ^ n) (attempts n S) (overhead n S) hm _ E

theorem chosenScale_spec {n : ℕ} (B : RationalBasis n) (hb : ValidInput B) :
    chosenScale B hb ∈ scaleGrid B hb.1 ∧
      (chosenScale B hb : ℝ) ≤ shortestLength B ∧
      shortestLength B ≤ (1 + eta n) * (chosenScale B hb : ℝ) :=
  (scaleGrid_coverage B hb.1 hb.2).choose_spec

theorem scaleGrid_nodup {n : ℕ} (B : RationalBasis n) (hb : ValidInput B) :
    (scaleGrid B hb.1).Nodup := by
  have hpos : 0 < rationalEta n := by
    unfold rationalEta
    have hn : (0 : ℚ) < n := by exact_mod_cast (show 0 < n from hb.1)
    positivity
  have hmono : StrictMono (scaleAt B) := strictMono_nat_of_lt_succ fun j => by
    rw [scaleAt_succ]
    have hj := scaleAt_pos B hb.1 hb.2 j
    nlinarith
  exact ((List.nodup_range).filter _).map hmono.injective

def trialEvent {n : ℕ} (B : RationalBasis n) (v : Vec n) (i : SourceOfFailure) :
    Set (Candidate B × Visit n) := {o | badVisit B v o.2 i}

/-- Name the continuations of the frozen trial so that each conditional
probability can be checked with only its own bind in view. -/
def stopVisit {n : ℕ} {B : RationalBasis n} (b : Candidate B) (v : Visit n) (e : Stop) :
    Comp (Candidate B × Visit n) :=
  Comp.pure (b, {v with stop := some e})

def trialAfterRoot {n : ℕ} {B : RationalBasis n} (b : Candidate B) (v : Visit n)
    (d : GridData n) (z : Vec n) : Comp (Candidate B × Visit n) :=
  let atRoot := {v with rooted := some (d,z)}
  (build (inputSize B) d (treeDepth n) z).bind fun
    | .error e => stopVisit b atRoot e
    | .ok xs => (build (inputSize B) d (treeDepth n) z).bind fun
      | .error e => stopVisit b atRoot e
      | .ok ys => mapC (fun (out : SearchResult B) =>
          (out.best,{atRoot with stop := out.stop,trees := some (xs,ys)}))
          (terminal d z xs ys b)

def trialAfterReduction {n : ℕ} {B : RationalBasis n} (b : Candidate B) (v : Visit n)
    (g' : Gamma n) : Comp (Candidate B × Visit n) :=
  (root B g' v.ell).bind fun
    | .error e => stopVisit b v e
    | .ok (d,z) => trialAfterRoot b v d z

def trialAfterGamma {n : ℕ} {B : RationalBasis n} (red : Reduction)
    (b : Candidate B) (v : Visit n) (g : Gamma n) : Comp (Candidate B × Visit n) :=
  (preprocess red (inputSize B) v.ell g).bind fun
    | .error e => stopVisit b v e
    | .ok g' => trialAfterReduction b v g'

def trialAfterPrime {n : ℕ} {B : RationalBasis n} (red : Reduction)
    (b : Candidate B) (ell : ℚ) (p : ℕ) : Comp (Candidate B × Visit n) :=
  let start : Visit n := {ell := ell, tested := some p}
  (gamma B p).bind fun
    | .error e => stopVisit b start e
    | .ok g => trialAfterGamma red b {start with draw := some g} g

theorem trial_steps {n : ℕ} {B : RationalBasis n} (r : Reduction) (ell : ℚ) (b : Candidate B) :
    trial r ell b = (primeSearch B ell).bind (fun
      | .error e => stopVisit b {ell := ell} e
      | .ok p => trialAfterPrime r b ell p) := rfl

private def scaleStep {n : ℕ} {B : RationalBasis n} (r : Reduction)
    (acc : Comp (BasicResult B)) (ell : ℚ) : Comp (BasicResult B) :=
  acc.bind fun st => Comp.pay (packetGlue n (inputSize B))
    (mapC (fun (b,v) => ⟨b,v :: st.visits⟩) (trial r ell st.best))

private theorem trial_tag {n : ℕ} {B : RationalBasis n} (r : Reduction) (ell : ℚ)
    (b : Candidate B) (o : Candidate B × Visit n)
    (ho : o ∈ (trial r ell b).value.support) : o.2.ell = ell := by
  unfold trial at ho
  simp only [Comp.value_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨p, _, hp⟩ := ho
  cases p with
  | error e =>
    simp only [Comp.value_pure, PMF.mem_support_pure_iff] at hp
    subst o
    rfl
  | ok p =>
    simp only [Comp.value_bind, PMF.mem_support_bind_iff] at hp
    obtain ⟨g, _, hg⟩ := hp
    cases g with
    | error e =>
      simp only [Comp.value_pure, PMF.mem_support_pure_iff] at hg
      subst o
      rfl
    | ok g =>
      simp only [Comp.value_bind, PMF.mem_support_bind_iff] at hg
      obtain ⟨g', _, hred⟩ := hg
      cases g' with
      | error e =>
        simp only [Comp.value_pure, PMF.mem_support_pure_iff] at hred
        subst o
        rfl
      | ok g' =>
        simp only [Comp.value_bind, PMF.mem_support_bind_iff] at hred
        obtain ⟨dz, _, hroot⟩ := hred
        rcases dz with e | ⟨d,z⟩
        · simp only [Comp.value_pure, PMF.mem_support_pure_iff] at hroot
          subst o
          rfl
        · simp only [Comp.value_bind, PMF.mem_support_bind_iff] at hroot
          obtain ⟨xs, _, hx⟩ := hroot
          rcases xs with e | xs
          · simp only [Comp.value_pure, PMF.mem_support_pure_iff] at hx
            subst o
            rfl
          simp only [Comp.value_bind, PMF.mem_support_bind_iff] at hx
          obtain ⟨ys, _, hy⟩ := hx
          rcases ys with e | ys
          · simp only [Comp.value_pure, PMF.mem_support_pure_iff] at hy
            subst o
            rfl
          rw [value_mapC] at hy
          obtain ⟨out, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
          rfl

private theorem fold_scales_bad_le {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    (r : Reduction) (i : SourceOfFailure) (e : ℝ≥0∞)
    (h : ∀ b : Candidate B,
      (trial r (chosenScale B hb) b).value.toOuterMeasure (trialEvent B (target B hb) i) ≤ e)
    (scales : List ℚ) (hs : scales.Nodup) (acc : Comp (BasicResult B))
    (ha : acc.value.toOuterMeasure (bad B hb i) ≤ if chosenScale B hb ∈ scales then 0 else e) :
    (scales.foldl (scaleStep r) acc).value.toOuterMeasure (bad B hb i) ≤ e := by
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
      rintro ⟨b,v⟩ ⟨⟨w, hw, he, hi⟩, _⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hi
      · exact (hst ⟨w, hw, he, hi⟩).elim
    · have ha' : acc.value.toOuterMeasure (bad B hb i) ≤
          if chosenScale B hb ∈ scales then 0 else e := by
        simpa [show chosenScale B hb ≠ ell from fun h => hell h.symm] using ha
      unfold scaleStep
      refine (measure_le_add_of_comp_bind _ _ _ _ _ 0 ha' ?_).trans (by simp)
      intro st _ hst
      rw [Comp.value_pay, value_mapC, PMF.toOuterMeasure_map_apply]
      apply le_of_eq
      apply measure_eq_zero
      rintro ⟨b,v⟩ hv ⟨w, hw, he, hi⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hell ((trial_tag r ell st.best (b,w) hv).symm.trans he)
      · exact hst ⟨w, hw, he, hi⟩

theorem basic_bad_le {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    (r : Reduction) (i : SourceOfFailure) (e : ℝ≥0∞)
    (h : ∀ b : Candidate B,
      (trial r (chosenScale B hb) b).value.toOuterMeasure (trialEvent B (target B hb) i) ≤ e) :
    (basic r B hb).value.toOuterMeasure (bad B hb i) ≤ e := by
  apply fold_scales_bad_le hb r i e h _ (scaleGrid_nodup B hb)
  rw [Comp.value_pure, PMF.toOuterMeasure_pure_apply]
  rw [ite_eq_right (by simp [bad])]
  exact zero_le

end LossProbability
end LinftySVP.Layered.Main
