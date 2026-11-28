import LinftySVP.Layered.Proofs.ResourceProbability
import LinftySVP.Layered.Proofs.PrimeLoss

/-! Transport the probability of a resource interruption through the actual
prime, gamma, reduction and root continuations and the unique target scale. -/

noncomputable section

namespace LinftySVP.Layered.Main.ResourceTrial
open Algorithm Model LossProbability StopProbability ResourceProbability LossGeometry
open scoped Classical ENNReal

open private scaleStep trial_tag from LinftySVP.Layered.Proofs.LossProbability
open private passed_safe from LinftySVP.Layered.Proofs.PrimeLoss

def stopped {n : ℕ} {B : RationalBasis n} (e : Stop) : Set (Candidate B × Visit n) :=
  {out | out.2.stop = some e}

private def onPrime {n : ℕ} {B : RationalBasis n} (e : Stop) : Set (Candidate B × Visit n) :=
  {out | (∀ p ∈ out.2.tested, Nat.Prime p) ∧ out ∈ stopped e}

private theorem stop_zero {n : ℕ} {B : RationalBasis n} (b : Candidate B)
    (w : Visit n) {e i : Stop} (he : i ≠ e) :
    (stopVisit b w i).value.toOuterMeasure (stopped e) = 0 := by
  simp [stopVisit, stopped, PMF.toOuterMeasure_pure_apply, he]

private theorem primeLoop_avoids (n S Y r k : ℕ) (e : Stop)
    (he : e = .list ∨ e = .work) : avoids (primeLoop n S Y r k) e := by
  have hr : e ≠ .random := by rcases he with rfl | rfl <;> decide
  have hp : e ≠ .prime := by rcases he with rfl | rfl <;> decide
  have rounds (m s fee : ℕ) (test : ℕ → Bool) (r : ℕ) :
      avoids (testDraws m s fee test r) e := by
    induction r with
    | zero => exact avoids_pure (by simp)
    | succ r ih =>
      rw [testDraws]
      apply avoids_andThen (uniform_avoids hr)
      intro x _
      apply avoids_pay
      split
      · exact ih
      · exact avoids_pure (by simp)
  have test (p : ℕ) : avoids (primeTest n S p r) e := by
    unfold primeTest
    split_ifs
    · exact avoids_costed _ (by simp)
    · exact avoids_costed _ (by simp)
    · exact rounds _ _ _ _ _
  induction k with
  | zero => exact avoids_costed _ (by simpa using Ne.symm hp)
  | succ k ih =>
    rw [primeLoop]
    apply avoids_andThen (uniform_avoids hr)
    intro a _
    apply avoids_andThen (test (Y+a))
    intro passed _
    apply avoids_pay
    split
    · exact avoids_pure (by simp)
    · exact ih

private theorem primeSearch_avoids {n : ℕ} (B : RationalBasis n) (ell : ℚ) (e : Stop)
    (he : e = .list ∨ e = .work) : avoids (primeSearch B ell) e := by
  unfold primeSearch
  exact primeLoop_avoids _ _ _ _ _ e he

private theorem avoid_bind {n : ℕ} {B : RationalBasis n} {α : Type} {c : Comp (Answer α)}
    {f : Answer α → Comp (Candidate B × Visit n)} (b : Candidate B) (w : Visit n)
    (e : Stop) (M : ℝ≥0∞) (hc : avoids c e)
    (herr : ∀ i, f (.error i) = stopVisit b w i)
    (hf : ∀ x, .ok x ∈ c.value.support → (f (.ok x)).value.toOuterMeasure (stopped e) ≤ M) :
    (c.bind f).value.toOuterMeasure (stopped e) ≤ M := by
  apply answer_bind_le
  · intro i hi
    have hne : i ≠ e := fun h => hc (h ▸ hi)
    rw [herr, stop_zero b w hne]
    exact zero_le
  · exact hf

private theorem root_atom {n : ℕ} (B : RationalBasis n) (g : Gamma n) (ell : ℚ)
    (dz : GridData n × Vec n) :
    let d : GridData n := ⟨g,ell,mesh B g.p ell⟩
    (root B g ell).value (.ok dz) ≤ ((idealShift d).map (fun z => (d,z))) dz := by
  let d : GridData n := ⟨g,ell,mesh B g.p ell⟩
  have h : (root B g ell).value.toOuterMeasure (okEvent {dz}) ≤
      (idealShift d).toOuterMeasure ((fun z => (d,z)) ⁻¹' {dz}) := root_event_le B g ell {dz}
  have he : okEvent ({dz} : Set (GridData n × Vec n)) = {.ok dz} := by ext x; cases x <;> simp
  rwa [he, PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_singleton] at h

theorem after_root_le {n : ℕ} {B : RationalBasis n} (b : Candidate B) (w : Visit n) (e : Stop)
    (d : GridData n) (z : Vec n) (hc : ∀ xs, (build (inputSize B) d (treeDepth n) z).value (.ok xs) ≤
      idealBuild d (treeDepth n) z xs)
    (charge : List (Vec n) → List (Vec n) → ℝ≥0∞)
    (hTerm : ∀ xs ys, (terminal d z xs ys b).value.toOuterMeasure {out | out.stop = some e} ≤ charge xs ys) :
    (trialAfterRoot b w d z).value.toOuterMeasure (stopped e) ≤
      2 * risk (build (inputSize B) d (treeDepth n) z) e +
        mean (idealBuild d (treeDepth n) z) (fun xs =>
          mean (idealBuild d (treeDepth n) z) (charge xs)) := by
  let C := build (inputSize B) d (treeDepth n) z
  let P := idealBuild d (treeDepth n) z
  let V := {w with rooted := some (d,z)}
  let tail (xs ys : List (Vec n)) := mapC
    (fun (out : SearchResult B) => (out.best,{V with stop := out.stop, trees := some (xs,ys)}))
    (terminal d z xs ys b)
  let next (xs : List (Vec n)) := C.bind (fun | .error i => stopVisit b V i | .ok ys => tail xs ys)
  have herr (i : Stop) : (stopVisit b V i).value.toOuterMeasure (stopped e) ≤ if i = e then 1 else 0 := by
    simp [stopVisit, stopped, PMF.toOuterMeasure_pure_apply]
  have ht (xs ys : List (Vec n)) : (tail xs ys).value.toOuterMeasure (stopped e) ≤ charge xs ys := by
    dsimp only [tail]
    rw [value_mapC, PMF.toOuterMeasure_map_apply]
    exact hTerm xs ys
  have hn (xs : List (Vec n)) : (next xs).value.toOuterMeasure (stopped e) ≤
      risk C e + mean P (charge xs) :=
    stop_branch_le C P (fun | .error i => stopVisit b V i | .ok ys => tail xs ys)
      (stopped e) e (charge xs) hc herr (fun ys _ => ht xs ys)
  calc
    _ ≤ risk C e + mean P (fun xs => risk C e + mean P (charge xs)) :=
      stop_branch_le C P (fun | .error i => stopVisit b V i | .ok xs => next xs)
        (stopped e) e _ hc herr (fun xs _ => hn xs)
    _ = _ := by rw [mean_add, mean_const, two_mul, add_assoc]

private theorem after_reduction_le (a : Input) (red : Reduction) (b : Candidate a.B)
    (geom : GridGeometry red) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1)
    (w : Visit a.n) (hw : w.ell = ell) (g : Gamma a.n)
    (hg : ReducedAt red a ell g) (hp : g.p.Prime) (e : Stop) (hr : e ≠ .random)
    (M : ℝ≥0∞)
    (hAverage : ∀ (d : GridData a.n), d = ⟨g,ell,mesh a.B g.p ell⟩ → Admissible d →
      mean (idealShift d) (fun z => (trialAfterRoot b w d z).value.toOuterMeasure (stopped e)) ≤ M) :
    (trialAfterReduction b w g).value.toOuterMeasure (stopped e) ≤ M := by
  let R := root a.B g ell
  let d : GridData a.n := ⟨g,ell,mesh a.B g.p ell⟩
  by_cases hs : ∃ dz, .ok dz ∈ R.value.support
  · obtain ⟨⟨d',z⟩,hz⟩ := hs
    have hd' : d' = d := (root_return hz).1
    subst d' 
    have hd := (geom a ell he d z ⟨g,hg,hz⟩ hp).1
    have hM := hAverage d rfl hd
    have herr (i : Stop) :
        (stopVisit b w i).value.toOuterMeasure (stopped e) ≤ if i = e then 1 else 0 := by
      simp [stopVisit, stopped, PMF.toOuterMeasure_pure_apply]
    unfold trialAfterReduction
    rw [hw]
    refine le_trans ?_ (show risk R e + mean ((idealShift d).map (fun z => (d,z)))
      (fun dz => (trialAfterRoot b w dz.1 dz.2).value.toOuterMeasure (stopped e)) ≤ M by
        rw [risk_eq_zero (root_avoids a.B g ell hr), zero_add, mean_map]
        exact hM)
    refine stop_branch_le R _ _ (stopped e) e _ (root_atom a.B g ell) herr ?_
    rintro ⟨d',z⟩ _
    exact le_rfl
  · unfold trialAfterReduction
    rw [hw]
    refine avoid_bind (c := R) b w e M (root_avoids a.B g ell hr) (fun _ => rfl) ?_
    exact fun dz hz => (hs ⟨dz,hz⟩).elim

private theorem chosen_prime_bind_le {n : ℕ} {B : RationalBasis n} (red : Reduction)
    (b : Candidate B) (ell : ℚ) (e : Stop) (M : ℝ≥0∞)
    (c : Comp (Answer ℕ)) (hc : avoids c e)
    (hPass : ∀ p, .ok p ∈ c.value.support → p.Prime →
      (trialAfterPrime red b ell p).value.toOuterMeasure (stopped e) ≤ M) :
    (c.bind (fun | .error i => stopVisit b {ell := ell} i
                 | .ok p => trialAfterPrime red b ell p)).value.toOuterMeasure (onPrime e) ≤ M := by
  apply answer_bind_le
  · intro i hi
    change (stopVisit b {ell := ell} i).value.toOuterMeasure (onPrime e) ≤ M
    have hne : i ≠ e := fun h => hc (h ▸ hi)
    refine ((stopVisit b {ell := ell} i).value.toOuterMeasure.mono
      (show onPrime e ⊆ stopped e from fun _ hh => hh.2)).trans ?_
    have hz := stop_zero b {ell := ell} hne
    exact hz.le.trans (zero_le)
  · intro p hp
    change (trialAfterPrime red b ell p).value.toOuterMeasure (onPrime e) ≤ M
    by_cases hpr : p.Prime
    · exact ((trialAfterPrime red b ell p).value.toOuterMeasure.mono
        (show onPrime e ⊆ stopped e from fun _ hh => hh.2)).trans (hPass p hp hpr)
    · have hzero : (trialAfterPrime red b ell p).value.toOuterMeasure (onPrime e) = 0 := by
        apply measure_eq_zero
        intro out ho hb
        exact hpr (hb.1 p (by simp [(passed_safe red b ell p out ho).1]))
      rw [hzero]
      exact zero_le

private def primeVisit {n : ℕ} (ell : ℚ) (p : ℕ) : Visit n := {ell := ell, tested := some p}

private def gammaVisit {n : ℕ} (ell : ℚ) (p : ℕ) (g : Gamma n) : Visit n :=
  {primeVisit ell p with draw := some g}

private theorem after_gamma_case {n : ℕ} {B : RationalBasis n}
    (red : Reduction) (b : Candidate B) (ell : ℚ) (p : ℕ) (g : Gamma n)
    (e : Stop) (M : ℝ≥0∞)
    (hno : avoids (preprocess red (inputSize B) ell g) e)
    (hReach : ∀ g', .ok g' ∈ (preprocess red (inputSize B) ell g).value.support →
      (trialAfterReduction b (gammaVisit ell p g) g').value.toOuterMeasure (stopped e) ≤ M) :
    (trialAfterGamma red b (gammaVisit ell p g) g).value.toOuterMeasure (stopped e) ≤ M := by
  unfold trialAfterGamma
  exact avoid_bind (c := preprocess red (inputSize B) ell g)
    (f := fun | .error i => stopVisit b (gammaVisit ell p g) i
              | .ok g' => trialAfterReduction b (gammaVisit ell p g) g')
    b (gammaVisit ell p g) e M hno (fun _ => rfl) hReach

private theorem after_prime_case {n : ℕ} {B : RationalBasis n}
    (red : Reduction) (b : Candidate B) (ell : ℚ) (p : ℕ)
    (e : Stop) (M : ℝ≥0∞)
    (hno : avoids (gamma B p) e)
    (hReach : ∀ g, .ok g ∈ (gamma B p).value.support →
      (trialAfterGamma red b (gammaVisit ell p g) g).value.toOuterMeasure (stopped e) ≤ M) :
    (trialAfterPrime red b ell p).value.toOuterMeasure (stopped e) ≤ M := by
  unfold trialAfterPrime
  exact avoid_bind (c := gamma B p)
    (f := fun | .error i => stopVisit b (primeVisit ell p) i
              | .ok g => trialAfterGamma red b (gammaVisit ell p g) g)
    b (primeVisit ell p) e M hno (fun _ => rfl) hReach

private theorem reached_reduced_prime (a : Input) (red : Reduction) (ell : ℚ)
    (p : ℕ) (hp : p.Prime) (g g' : Gamma a.n)
    (hg : .ok g ∈ (gamma a.B p).value.support)
    (hg' : .ok g' ∈ (preprocess red a.S ell g).value.support) :
    g'.p.Prime := by
  obtain ⟨A, _, hA, _⟩ := reduced_return hg'
  rw [hA]
  change g.p.Prime
  rwa [gamma_prime_tag hg]

def RootContinuationBound (a : Input) (red : Reduction) (b : Candidate a.B) (ell : ℚ)
    (p : ℕ) (e : Stop) (M : ℝ≥0∞) : Prop :=
  ∀ (g g' : Gamma a.n), .ok g ∈ (gamma a.B p).value.support →
    .ok g' ∈ (preprocess red a.S ell g).value.support →
    ∀ (d : GridData a.n), d = ⟨g',ell,mesh a.B g'.p ell⟩ → Admissible d →
    mean (idealShift d) (fun z =>
      (trialAfterRoot b (gammaVisit ell p g) d z).value.toOuterMeasure (stopped e)) ≤ M

private theorem prime_continuation_le (a : Input) (red : Reduction) (b : Candidate a.B)
    (geom : GridGeometry red) (ell : ℚ) (hell : ell ∈ scaleGrid a.B a.valid.1)
    (p : ℕ) (hp : PrimeAt a ell p) (hpr : p.Prime) (e : Stop)
    (hr : e ≠ .random) (hb : e ≠ .basis) (M : ℝ≥0∞)
    (hAverage : RootContinuationBound a red b ell p e M) :
    (trialAfterPrime red b ell p).value.toOuterMeasure (stopped e) ≤ M := by
  refine after_prime_case red b ell p e M (gamma_avoids a.B p hr) ?_
  intro g hg
  refine after_gamma_case red b ell p g e M (preprocess_avoids red g ell hb) ?_
  intro g' hg'
  exact after_reduction_le a red b geom ell hell (gammaVisit ell p g) rfl g' ⟨g,⟨p,hp,hg⟩,hg'⟩
    (reached_reduced_prime a red ell p hpr g g' hg hg') e hr M (hAverage g g' hg hg')

private theorem trial_with_prime_bound {n : ℕ} {B : RationalBasis n} (red : Reduction)
    (b : Candidate B) (ell : ℚ) (e : Stop) (M : ℝ≥0∞)
    (hc : avoids (primeSearch B ell) e)
    (hPass : ∀ p, .ok p ∈ (primeSearch B ell).value.support → p.Prime →
      (trialAfterPrime red b ell p).value.toOuterMeasure (stopped e) ≤ M) :
    (trial red ell b).value.toOuterMeasure (onPrime e) ≤ M := by
  rw [trial_steps]
  exact chosen_prime_bind_le red b ell e M (primeSearch B ell) hc hPass

theorem trial_le (a : Input) (red : Reduction) (b : Candidate a.B)
    (geom : GridGeometry red) (e : Stop) (he : e = .list ∨ e = .work) (M : ℝ≥0∞)
    (hAverage : ∀ p, p.Prime → PrimeAt a (chosenScale a.B a.valid) p →
      RootContinuationBound a red b (chosenScale a.B a.valid) p e M) :
    (trial red (chosenScale a.B a.valid) b).value.toOuterMeasure (onPrime e) ≤ M := by
  let ell := chosenScale a.B a.valid
  have hscale := (chosenScale_spec a.B a.valid).1
  have hr : e ≠ .random := by rcases he with rfl | rfl <;> decide
  have hb : e ≠ .basis := by rcases he with rfl | rfl <;> decide
  refine trial_with_prime_bound red b ell e M (primeSearch_avoids a.B ell e he) ?_
  intro p hp hpr
  change PrimeAt a ell p at hp
  exact prime_continuation_le a red b geom ell hscale p hp hpr e hr hb M (hAverage p hpr hp)

private def visited (a : Input) (e : Stop) : Set (BasicResult a.B) :=
  {s | ∃ v ∈ s.visits, v.ell = chosenScale a.B a.valid ∧
    (∀ p ∈ v.tested, Nat.Prime p) ∧ v.stop = some e}

theorem basic_le (a : Input) (red : Reduction) (e : Stop) (M : ℝ≥0∞)
    (hb : ∀ b : Candidate a.B, (trial red (chosenScale a.B a.valid) b).value.toOuterMeasure (onPrime e) ≤ M) :
    (basic red a.B a.valid).value.toOuterMeasure (Interrupted a e) ≤ M := by
  refine ((basic red a.B a.valid).value.toOuterMeasure.mono (show Interrupted a e ⊆ visited a e from ?_)).trans ?_
  · rintro s ⟨v,hv,he,hp,_,hs⟩
    exact ⟨v,hv,he,hp,hs⟩
  have fold (scales : List ℚ) (hn : scales.Nodup) (acc : Comp (BasicResult a.B))
      (ha : acc.value.toOuterMeasure (visited a e) ≤ if chosenScale a.B a.valid ∈ scales then 0 else M) :
      (scales.foldl (scaleStep red) acc).value.toOuterMeasure (visited a e) ≤ M := by
    induction scales generalizing acc with
    | nil => simpa using ha
    | cons ell scales ih =>
      obtain ⟨hne, hnd⟩ := List.nodup_cons.mp hn
      apply ih hnd
      by_cases he : ell = chosenScale a.B a.valid
      · subst ell
        simp only [hne, ite_false]
        unfold scaleStep
        refine (measure_le_add_of_comp_bind _ _ _ _ 0 M (by simpa using ha) ?_).trans (by simp)
        intro st _ hst
        rw [Comp.value_pay, value_mapC, PMF.toOuterMeasure_map_apply]
        refine ((trial red (chosenScale a.B a.valid) st.best).value.toOuterMeasure.mono ?_).trans (hb st.best)
        rintro ⟨_,v⟩ ⟨w,hw,he,hp,hs⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨hp,hs⟩
        · exact (hst ⟨w,hw,he,hp,hs⟩).elim
      · have ha' : acc.value.toOuterMeasure (visited a e) ≤
            if chosenScale a.B a.valid ∈ scales then 0 else M :=
          by simpa [Ne.symm he] using ha
        unfold scaleStep
        refine (measure_le_add_of_comp_bind _ _ _ _ _ 0 ha' ?_).trans (by simp)
        intro st _ hst
        rw [Comp.value_pay, value_mapC, PMF.toOuterMeasure_map_apply]
        apply le_of_eq
        apply measure_eq_zero
        rintro ⟨b,v⟩ hv ⟨w,hw,hell,hp,hs⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact he ((trial_tag red ell st.best (b,w) hv).symm.trans hell)
        · exact hst ⟨w,hw,hell,hp,hs⟩
  apply fold _ (scaleGrid_nodup a.B a.valid)
  simp [visited, PMF.toOuterMeasure_pure_apply]

end LinftySVP.Layered.Main.ResourceTrial
