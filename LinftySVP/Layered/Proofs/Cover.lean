import LinftySVP.Layered.Main.Obligations

/-! Coverage of the six failure events by the actual scale-visit transcript. -/

noncomputable section

namespace LinftySVP.Layered.Main

open Algorithm Structured Model Moments
open Search.Terminal (TaggedID)
open scoped Classical

private theorem shortest_of_norm_le {n : ℕ} {B : RationalBasis n} {v w : Candidate B}
    (hw : IsShortestInfinity B w.val) (h : infNorm v.val ≤ infNorm w.val) :
    IsShortestInfinity B v.val :=
  ⟨v.property.1, v.property.2, fun x hx hn => h.trans (hw.2.2 x hx hn)⟩

private theorem update_finds_shortest {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    (best : Candidate B) {v : Vec n} (hv : IsShortestInfinity B v) :
    IsShortestInfinity B (update best v).val := by
  let w : Candidate B := ⟨v, hv.1, hv.2.1⟩
  change IsShortestInfinity B (Amplification.updateCandidate best (checked B w.val)).val
  rw [checked_candidate B hb w]
  exact Amplification.updateCandidate_accepts_shortest best (some w) hv

private theorem labels_agree {n : ℕ} {B : RationalBasis n} (hB : B.det ≠ 0)
    (g : Gamma n) (z : Vec n) {x y : Vec n} (h : x-y ∈ lattice B) :
    label B g z x = label B g z y := by
  obtain ⟨a, ha⟩ := (mem_lattice_iff B _).mp h
  have hxy : x-z = (y-z) + latticeMap B a := by rw [ha]; abel
  unfold label
  cases pivot g.u with
  | none => rfl
  | some j =>
    dsimp only
    have hcoord : (rationalInverse B).mulVec (x-z) j =
        (rationalInverse B).mulVec (y-z) j + (a j : ℚ) := by
      rw [hxy, Matrix.mulVec_add, inverse_mul_latticeMap B hB, Pi.add_apply]
    have hcast : (g.p : ℚ) * (a j : ℚ) = (((g.p : ℤ) * a j : ℤ) : ℚ) := by
      simp only [Int.cast_mul, Int.cast_natCast]
    have hfloor : ⌊(g.p : ℚ) * (rationalInverse B).mulVec (x-z) j⌋ =
        ⌊(g.p : ℚ) * (rationalInverse B).mulVec (y-z) j⌋ + (g.p : ℤ) * a j := by
      rw [hcoord, mul_add, hcast, Int.floor_add_intCast]
    rw [hfloor, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero]

private def HasDifference {n : ℕ} (v : Vec n) (ps : List (Vec n × Vec n)) : Prop :=
  ∃ p ∈ ps, p.1-p.2 = v

private theorem terminalScan_hit {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    {v : Vec n} (hv : IsShortestInfinity B v) (fee : ℕ) (ps : List (Vec n × Vec n))
    (left : ℕ) (b : Candidate B) (out : SearchResult B)
    (h : IsShortestInfinity B b.val ∨ HasDifference v ps)
    (ho : out ∈ (terminalScan fee ps left b).value.support) (hstop : out.stop = none) :
    IsShortestInfinity B out.best.val := by
  induction ps generalizing left b out with
  | nil =>
    simp only [terminalScan, costed_value, PMF.mem_support_pure_iff] at ho
    subst out
    simpa [HasDifference] using h
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    cases hw : guardWork left fee with
    | error e =>
      simp only [terminalScan, hw, costed_value, PMF.mem_support_pure_iff] at ho
      subst out
      cases hstop
    | ok rest =>
      simp only [terminalScan, hw, Comp.value_pay] at ho
      apply ih rest (update b (x-y)) out _ ho hstop
      rcases h with h | ⟨p, hp, hd⟩
      · exact Or.inl (shortest_of_norm_le h (update_norm b _))
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inl (hd.symm ▸ update_finds_shortest hb b hv)
        · exact Or.inr ⟨p, hp, hd⟩

private def reportValues {n : ℕ} (L T : OccurrenceList (Vec n)) (ell : ℚ)
    (g : Search.Terminal.Group (TaggedID L T)) : List (Vec n × Vec n) :=
  (Search.Terminal.groupReports L T (inside ell) (Search.Terminal.threshold n) g).map
    (fun ij => (L.value ij.1, T.value ij.2))

private def terminalGroup {n : ℕ} {B : RationalBasis n} (L T : OccurrenceList (Vec n))
    (ell : ℚ) (fee : ℕ) (acc : Comp (SearchResult B × ℕ))
    (g : Search.Terminal.Group (TaggedID L T)) :
    Comp (SearchResult B × ℕ) :=
  acc.bind fun (v,left) =>
    if v.stop.isSome then Comp.pure (v,left) else
    let l := (Search.Terminal.leftIds g).length
    let r := (Search.Terminal.rightIds g).length
    let setup := (if l+r ≤ Search.Terminal.threshold n then 1+l*r else 1+2^n+l+r) * fee
    match guardWork left setup with
    | .error e => costed 3 (⟨v.best,some e⟩,0)
    | .ok rem =>
      let pairs := Search.Terminal.groupReports L T (inside ell) (Search.Terminal.threshold n) g
      Comp.pay setup (mapC (fun out => (out,rem - pairs.length * fee))
        (terminalScan fee (reportValues L T ell g) rem v.best))

/-- A completed group has a completed predecessor. Its report stream can
improve the incumbent, including when the shortest difference was already found. -/
private theorem terminalGroup_hit {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    {v : Vec n} (hv : IsShortestInfinity B v) (L T : OccurrenceList (Vec n)) (ell : ℚ)
    (fee : ℕ) (acc : Comp (SearchResult B × ℕ)) (g : Search.Terminal.Group (TaggedID L T))
    (out : SearchResult B × ℕ) (ho : out ∈ (terminalGroup L T ell fee acc g).value.support)
    (hstop : out.1.stop = none) :
    ∃ st ∈ acc.value.support, st.1.stop = none ∧
      (IsShortestInfinity B st.1.best.val ∨ HasDifference v (reportValues L T ell g) →
        IsShortestInfinity B out.1.best.val) := by
  rw [terminalGroup, Comp.value_bind] at ho
  obtain ⟨⟨s,left⟩, hs, ho⟩ := (PMF.mem_support_bind_iff ..).mp ho
  dsimp only at ho
  by_cases hsome : s.stop.isSome
  · simp only [ite_eq_left hsome, Comp.value_pure, PMF.mem_support_pure_iff] at ho
    subst out
    change s.stop = none at hstop
    simp [hstop] at hsome
  · have hn : s.stop = none := by
      cases h : s.stop with
      | none => rfl
      | some e => simp [h] at hsome
    refine ⟨(s,left), hs, hn, ?_⟩
    rw [ite_eq_right hsome] at ho
    split at ho
    · simp only [costed_value, PMF.mem_support_pure_iff] at ho
      subst out
      cases hstop
    · rw [Comp.value_pay, value_mapC] at ho
      obtain ⟨o, hscan, rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
      intro h
      exact terminalScan_hit hb hv fee _ _ s.best o h hscan hstop

private theorem terminalGroups_hit {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    {v : Vec n} (hv : IsShortestInfinity B v) (L T : OccurrenceList (Vec n)) (ell : ℚ)
    (fee : ℕ) (gs : List (Search.Terminal.Group (TaggedID L T))) (acc : Comp (SearchResult B × ℕ))
    (h : ∀ st ∈ acc.value.support, st.1.stop = none →
      IsShortestInfinity B st.1.best.val ∨ ∃ g ∈ gs, HasDifference v (reportValues L T ell g))
    (out : SearchResult B × ℕ)
    (ho : out ∈ (gs.foldl (terminalGroup L T ell fee) acc).value.support)
    (hstop : out.1.stop = none) : IsShortestInfinity B out.1.best.val := by
  induction gs generalizing acc with
  | nil => simpa using h out ho hstop
  | cons g gs ih =>
    apply ih (terminalGroup L T ell fee acc g) _ ho
    intro st hst hnone
    obtain ⟨prev, hprev, hpnone, hstep⟩ := terminalGroup_hit hb hv L T ell fee acc g st hst hnone
    rcases h prev hprev hpnone with hgood | ⟨g', hg', hhit⟩
    · exact Or.inl (hstep (Or.inl hgood))
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact Or.inl (hstep (Or.inr hhit))
      · exact Or.inr ⟨g', hg', hhit⟩

private theorem terminalWith_hit {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    {v : Vec n} (hv : IsShortestInfinity B v) (fee work : ℕ) (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (b : Candidate B) (out : SearchResult B)
    (hp : ∃ x ∈ xs, ∃ y ∈ ys, x-y = v ∧ Geometry.targetCompatible d.ell x y)
    (ho : out ∈ (terminalWith fee work d z xs ys b).value.support) (hstop : out.stop = none) :
    IsShortestInfinity B out.best.val := by
  let L := OccurrenceList.ofList xs
  let T := OccurrenceList.ofList ys
  let gs := Search.Terminal.labelGroups L T (label B d.gamma z)
  obtain ⟨x, hx, y, hy, he, hc⟩ := hp
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  change L.value i - T.value j = v at he
  change Geometry.targetCompatible d.ell (L.value i) (T.value j) at hc
  have hl := labels_agree hb.2 d.gamma z (he.symm ▸ hv.1)
  have hcomp : Search.Terminal.Compatible (inside d.ell) (L.value i) (T.value j) := by
    simpa only [Search.Terminal.Compatible, inside, decide_eq_true_eq, Geometry.targetCompatible,
      Geometry.targetCoordinate, Set.mem_Ico, neg_div] using hc
  have hreport := (Search.Terminal.mem_reports L T (label B d.gamma z)
    (inside d.ell) (Search.Terminal.threshold n) (i,j)).mpr ⟨hl, hcomp⟩
  obtain ⟨g, hg, hij⟩ := List.mem_flatMap.mp hreport
  have hhit : ∃ grp ∈ gs, HasDifference v (reportValues L T d.ell grp) :=
    ⟨g, hg, (L.value i, T.value j), List.mem_map.mpr ⟨(i,j), hij, rfl⟩, he⟩
  unfold terminalWith at ho
  dsimp only at ho
  split at ho
  · simp only [costed_value, PMF.mem_support_pure_iff] at ho
    subst out
    cases hstop
  · rw [Comp.value_pay, value_mapC] at ho
    obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
    exact terminalGroups_hit hb hv L T d.ell fee gs _ (fun _ _ _ => Or.inr hhit) s hs hstop

private theorem answer_support {α β : Type} {x : Comp (Answer α)}
    {f : Answer α → Comp β} {P : β → Prop}
    (onError : ∀ e, ∀ o ∈ (f (.error e)).value.support, P o)
    (onSuccess : ∀ v, Except.ok v ∈ x.value.support → ∀ o ∈ (f (.ok v)).value.support, P o) :
    ∀ o ∈ (x.bind f).value.support, P o := by
  intro o ho
  rw [Comp.value_bind] at ho
  obtain ⟨ans, ha, ho⟩ := (PMF.mem_support_bind_iff ..).mp ho
  cases ans with
  | error e => exact onError e o ho
  | ok v => exact onSuccess v ha o ho

/-- The scale tag never changes. A visit without a stop records the two trees
and the completed terminal call from that visit. -/
private theorem trial_trace {n : ℕ} {B : RationalBasis n} (r : Reduction)
    (ell : ℚ) (b : Candidate B) (o : Candidate B × Visit n)
    (ho : o ∈ (trial r ell b).value.support) :
    o.2.ell = ell ∧ (o.2.stop = none → ∃ d z xs ys, d.ell = ell ∧
      (xs,ys) ∈ o.2.trees ∧
        (⟨o.1,none⟩ : SearchResult B) ∈ (terminal d z xs ys b).value.support) := by
  let P (o : Candidate B × Visit n) := o.2.ell = ell ∧
    (o.2.stop = none → ∃ d z xs ys, d.ell = ell ∧ (xs,ys) ∈ o.2.trees ∧
      (⟨o.1,none⟩ : SearchResult B) ∈ (terminal d z xs ys b).value.support)
  suffices h : ∀ w ∈ (trial r ell b).value.support, P w from h o ho
  have failed (a : Visit n) (ha : a.ell = ell) (e : Stop)
      (w : Candidate B × Visit n)
      (hw : w ∈ (Comp.pure (b,{a with stop := some e})).value.support) : P w := by
    simp only [Comp.value_pure, PMF.mem_support_pure_iff] at hw
    subst w
    exact ⟨ha, by simp⟩
  unfold trial
  apply answer_support
  · exact failed {ell := ell} rfl
  intro p _
  apply answer_support
  · exact failed {ell := ell, tested := some p} rfl
  intro g _
  let drawn : Visit n := {ell := ell, tested := some p, draw := some g}
  apply answer_support
  · exact failed drawn rfl
  intro g' _
  apply answer_support
  · exact failed drawn rfl
  rintro ⟨d,z⟩ hroot
  let rooted := {drawn with rooted := some (d,z)}
  apply answer_support
  · exact failed rooted rfl
  intro xs _
  apply answer_support
  · exact failed rooted rfl
  intro ys _ w hw
  rw [value_mapC] at hw
  obtain ⟨⟨best,stop⟩, hterm, rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
  refine ⟨rfl, fun hnone => ?_⟩
  change stop = none at hnone
  subst stop
  exact ⟨d, z, xs, ys, congrArg GridData.ell (root_return hroot).1, by simp, hterm⟩

private theorem trial_covered {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    (r : Reduction) (ell : ℚ) (b : Candidate B) (o : Candidate B × Visit n)
    (ho : o ∈ (trial r ell b).value.support) :
    o.2.ell = ell ∧ (IsShortestInfinity B o.1.val ∨
      ∃ i, badVisit B (target B hb) o.2 i) := by
  obtain ⟨hell, hfinished⟩ := trial_trace r ell b o ho
  refine ⟨hell, ?_⟩
  by_cases hp : ∀ p ∈ o.2.tested, p.Prime
  · by_cases hg : ∀ g ∈ o.2.draw, ¬badGamma B o.2.ell g
    · cases hs : o.2.stop with
      | some e =>
        right
        cases e with
        | prime => exact ⟨.prime, Or.inl hs⟩
        | basis => exact ⟨.superlattice, hp, Or.inl hs⟩
        | random => exact ⟨.finiteRandom, hs⟩
        | list => exact ⟨.resource, hp, hg, Or.inl hs⟩
        | work => exact ⟨.resource, hp, hg, Or.inr hs⟩
      | none =>
        by_cases hm : ∀ dz ∈ o.2.rooted, ¬fewMidpoints dz.1 dz.2 (target B hb)
        · obtain ⟨d, z, xs, ys, hd, htrees, hterm⟩ := hfinished hs
          by_cases hmiss : missedPair o.2.ell (target B hb) xs ys
          · exact Or.inr ⟨.extraction, hp, hs, hg, hm, (xs,ys), htrees, hmiss⟩
          · left
            have hpair : ∃ x ∈ xs, ∃ y ∈ ys, x-y = target B hb ∧
                Geometry.targetCompatible d.ell x y := by
              rw [hd, ← hell]
              exact Classical.not_not.mp hmiss
            exact terminalWith_hit hb (exists_isShortestInfinity B hb.1 hb.2).choose_spec
              _ _ d z xs ys b ⟨o.1,none⟩ hpair hterm rfl
        · push Not at hm
          exact Or.inr ⟨.midpoint, hp, hg, hm⟩
    · push Not at hg
      exact Or.inr ⟨.superlattice, hp, Or.inr hg⟩
  · push Not at hp
    exact Or.inr ⟨.prime, Or.inr hp⟩

private def scaleStep {n : ℕ} {B : RationalBasis n} (r : Reduction)
    (acc : Comp (BasicResult B)) (ell : ℚ) : Comp (BasicResult B) :=
  acc.bind fun st => Comp.pay (packetGlue n (inputSize B))
    (mapC (fun (b,v) => ⟨b,v :: st.visits⟩) (trial r ell st.best))

private def CoveredResult {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    (s : BasicResult B) : Prop :=
  s ∈ good B ∨ ∃ i, s ∈ bad B hb i

private theorem scaleStep_covered {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    (r : Reduction) (acc : Comp (BasicResult B)) (ell : ℚ)
    (h : ell = chosenScale B hb ∨ ∀ s ∈ acc.value.support, CoveredResult hb s)
    (s : BasicResult B) (hs : s ∈ (scaleStep r acc ell).value.support) :
    CoveredResult hb s := by
  rw [scaleStep, Comp.value_bind] at hs
  obtain ⟨prev, hprev, hs⟩ := (PMF.mem_support_bind_iff ..).mp hs
  rw [Comp.value_pay, value_mapC] at hs
  obtain ⟨⟨b,v⟩, htrial, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
  rcases h with hscale | hprev'
  · obtain ⟨hv, h⟩ := trial_covered hb r ell prev.best (b,v) htrial
    rcases h with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, v, List.mem_cons_self, hv.trans hscale, hi⟩
  · rcases hprev' prev hprev with hgood | ⟨i, a, ha, hscale, hbad⟩
    · exact Or.inl (shortest_of_norm_le hgood (trial_norm r ell prev.best (b,v) htrial))
    · exact Or.inr ⟨i, a, List.mem_cons_of_mem _ ha, hscale, hbad⟩

private theorem fold_scales_covered {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    (r : Reduction) (scales : List ℚ) (acc : Comp (BasicResult B))
    (h : chosenScale B hb ∈ scales ∨ ∀ s ∈ acc.value.support, CoveredResult hb s) :
    ∀ s ∈ (scales.foldl (scaleStep r) acc).value.support, CoveredResult hb s := by
  induction scales generalizing acc with
  | nil => exact h.resolve_left (by simp)
  | cons ell scales ih =>
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with he | ht
      · exact Or.inr (scaleStep_covered hb r acc ell (Or.inl he.symm))
      · exact Or.inl ht
    · exact Or.inr (scaleStep_covered hb r acc ell (Or.inr h))

theorem cover_holds : ForReductions fun r => GridGeometry r → Covered r := by
  intro r _ _ a s hs hns
  have hscale := (scaleGrid_coverage a.B a.valid.1 a.valid.2).choose_spec.1
  exact (fold_scales_covered a.valid r _ _ (Or.inl hscale) s hs).resolve_left hns

end LinftySVP.Layered.Main
