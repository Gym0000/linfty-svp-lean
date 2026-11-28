import LinftySVP.Layered.Proofs.LossProbability

/-! Probability and support of the actual stop tags in the counted model. -/

noncomputable section

namespace LinftySVP.Layered.Main.StopProbability
open Algorithm Model LossProbability
open scoped Classical ENNReal

def errorEvent (α : Type) (e : Stop) : Set (Answer α) := {Except.error e}

def avoids {α : Type} (c : Comp (Answer α)) (e : Stop) : Prop :=
  Except.error e ∉ c.value.support

theorem avoids_pure {α : Type} {v : Answer α} {e : Stop} (h : v ≠ .error e) :
    avoids (Comp.pure v) e := by
  simpa [avoids, ne_comm] using h

theorem avoids_costed {α : Type} {v : Answer α} {e : Stop} (fee : ℕ)
    (h : v ≠ .error e) : avoids (costed fee v) e := by
  simpa [avoids, ne_comm] using h

theorem avoids_pay {α : Type} {c : Comp (Answer α)} {e : Stop} (fee : ℕ)
    (h : avoids c e) : avoids (Comp.pay fee c) e := by simpa [avoids] using h

theorem avoids_andThen {α β : Type} {c : Comp (Answer α)} {f : α → Comp (Answer β)}
    {e : Stop} (hc : avoids c e) (hf : ∀ a, .ok a ∈ c.value.support → avoids (f a) e) :
    avoids (andThen c f) e := by
  rw [avoids, andThen, Comp.value_bind]
  intro hs
  obtain ⟨a, ha, hs⟩ := (PMF.mem_support_bind_iff ..).mp hs
  cases a with
  | error i =>
    simp only [Comp.value_pure, PMF.mem_support_pure_iff, Except.error.injEq] at hs
    exact hc (hs ▸ ha)
  | ok a => exact (hf a ha) hs

theorem uniform_avoids {m s : ℕ} {e : Stop} (he : e ≠ .random) : avoids (uniform m s) e := by
  rw [avoids, uniform, value_mapC]
  rintro h
  obtain ⟨x, _, hx⟩ := (PMF.mem_support_map_iff ..).mp h
  split at hx
  · cases hx
  · exact he (Except.error.inj hx.symm)

theorem bernoulli_avoids (q : ℚ) (s : ℕ) {e : Stop} (he : e ≠ .random) :
    avoids (bernoulli q s) e :=
  avoids_andThen (uniform_avoids he) (fun _ _ => avoids_costed _ (by simp))

theorem gamma_avoids {n : ℕ} (B : RationalBasis n) (p : ℕ) {e : Stop} (he : e ≠ .random) :
    avoids (gamma B p) e :=
  avoids_andThen (uniform_avoids he) (fun _ _ => avoids_costed _ (by simp))

theorem shift_avoids {n : ℕ} (S : ℕ) (d : GridData n) {e : Stop} (he : e ≠ .random) :
    avoids (shift S d) e :=
  avoids_andThen (uniform_avoids he) (fun _ _ => avoids_costed _ (by simp))

theorem root_avoids {n : ℕ} (B : RationalBasis n) (g : Gamma n) (ell : ℚ) {e : Stop}
    (he : e ≠ .random) : avoids (root B g ell) e :=
  avoids_andThen (shift_avoids _ _ he) (fun _ _ => avoids_costed _ (by simp))

theorem preprocess_avoids (red : Reduction) {n S : ℕ} (g : Gamma n) (ell : ℚ) {e : Stop}
    (he : e ≠ .basis) : avoids (preprocess red S ell g) e := by
  rw [avoids, preprocess, Comp.value_bind]
  intro h
  obtain ⟨o, _, ho⟩ := (PMF.mem_support_bind_iff ..).mp h
  rw [costed_value, PMF.mem_support_pure_iff] at ho
  cases o with
  | none => exact he (Except.error.inj ho)
  | some A =>
    dsimp only at ho
    split at ho
    · cases ho
    · exact he (Except.error.inj ho)

theorem append_ne_error {α : Type} (C : ℕ) (xs : List α) (x : α) {e : Stop}
    (he : e ≠ .list) : appendBelow C xs x ≠ .error e := by
  unfold appendBelow guardList
  split <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure, Ne.symm he]

theorem guardWork_ne_error (left fee : ℕ) {e : Stop} (he : e ≠ .work) :
    guardWork left fee ≠ .error e := by
  rw [guardWork_def]
  split <;> simp [Ne.symm he]

theorem leaf_avoids {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) {e : Stop}
    (hr : e ≠ .random) (hl : e ≠ .list) : avoids (leaf S d c) e := by
  have step (xs : List (Vec n)) : avoids (leafStep S d c xs) e := by
    unfold leafStep
    apply avoids_andThen (uniform_avoids hr)
    intro a _
    apply avoids_pay
    split
    · apply avoids_andThen (bernoulli_avoids _ _ hr)
      intro keep _
      apply avoids_costed
      split
      · exact append_ne_error _ _ _ hl
      · simp
    · exact avoids_pure (by simp)
  let loop : ℕ → Comp (Answer (List (Vec n))) := Nat.rec (costed 3 (.ok []))
    (fun _ acc => andThen acc (leafStep S d c))
  have hloop (j : ℕ) : avoids (loop j) e := by
    induction j with
    | zero => exact avoids_costed _ (by simp)
    | succ j ih => exact avoids_andThen ih (fun xs _ => step xs)
  rw [avoids, leaf, value_mapC]
  intro h
  obtain ⟨o, ho, he⟩ := (PMF.mem_support_map_iff ..).mp h
  cases o with
  | error i =>
    change Except.error i = Except.error e at he
    cases he
    exact hloop _ ho
  | ok xs => cases he

theorem mergeScan_avoids {n : ℕ} (fee cap : ℕ) (draw : Comp (Answer Bool)) (R r : ℚ)
    (ps : List (Vec n × Vec n)) (left : ℕ) (xs : List (Vec n)) {e : Stop}
    (hd : avoids draw e) (hl : e ≠ .list) (hw : e ≠ .work) :
    avoids (mergeScanWith fee cap draw R r ps left xs) e := by
  induction ps generalizing left xs with
  | nil => exact avoids_costed _ (by simp)
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    rw [mergeScanWith]
    cases hg : guardWork left fee with
    | error i =>
      apply avoids_costed
      intro h
      exact guardWork_ne_error _ _ hw (hg.trans (congrArg Except.error (Except.error.inj h)))
    | ok rest =>
      apply avoids_pay
      split
      · apply avoids_andThen hd
        intro keep _
        cases hi : (if keep then appendBelow cap xs (x-y) else .ok xs) with
        | error i =>
          apply avoids_pure
          intro h
          have hv : (if keep then appendBelow cap xs (x-y) else .ok xs) = .error e := hi.trans h
          split at hv
          · exact append_ne_error _ _ _ hl hv
          · cases hv
        | ok ys => exact ih rest ys
      · exact ih rest xs

theorem build_avoids {n : ℕ} (S : ℕ) (d : GridData n) (k : ℕ) (c : Vec n) {e : Stop}
    (hr : e ≠ .random) (hl : e ≠ .list) (hw : e ≠ .work) : avoids (build S d k c) e := by
  induction k generalizing c with
  | zero => exact avoids_pay _ (leaf_avoids S d c hr hl)
  | succ k ih =>
    rw [build]
    apply avoids_pay
    apply avoids_andThen (shift_avoids _ _ hr)
    intro a _
    apply avoids_andThen (ih a)
    intro xs _
    apply avoids_andThen (ih _)
    intro ys _
    unfold merge reserved
    dsimp only
    split
    · rename_i i hi
      apply avoids_costed
      intro h
      exact guardWork_ne_error _ _ hw (hi.trans (congrArg Except.error (Except.error.inj h)))
    · exact avoids_pay _ (mergeScan_avoids _ _ _ _ _ _ _ _ (bernoulli_avoids _ _ hr) hl hw)

private theorem terminalScan_stop {n : ℕ} {B : RationalBasis n} (fee : ℕ)
    (ps : List (Vec n × Vec n)) (left : ℕ) (best : Candidate B) (e : Stop)
    (he : e ≠ .work) (out : SearchResult B)
    (ho : out ∈ (terminalScan fee ps left best).value.support) : out.stop ≠ some e := by
  induction ps generalizing left best with
  | nil =>
    simp only [terminalScan, costed_value, PMF.mem_support_pure_iff] at ho
    simp [ho]
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    cases hg : guardWork left fee with
    | error i =>
      simp only [terminalScan, hg, costed_value, PMF.mem_support_pure_iff] at ho
      subst out
      intro heq
      exact guardWork_ne_error _ _ he (hg.trans (congrArg Except.error (Option.some.inj heq)))
    | ok rem => exact ih rem (update best (x-y)) (by simpa [terminalScan, hg] using ho)

theorem terminal_stop {n : ℕ} {B : RationalBasis n} (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (best : Candidate B) (e : Stop) (he : e ≠ .work)
    (out : SearchResult B) (ho : out ∈ (terminal d z xs ys best).value.support) :
    out.stop ≠ some e := by
  unfold terminal terminalWith at ho
  dsimp only at ho
  split at ho
  · rename_i i hi
    simp only [costed_value, PMF.mem_support_pure_iff] at ho
    subst out
    intro heq
    exact guardWork_ne_error _ _ he (hi.trans (congrArg Except.error (Option.some.inj heq)))
  · simp only [Comp.value_pay, value_mapC] at ho
    obtain ⟨⟨out', spent⟩, ho', rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
    rename_i rem _
    let L := Moments.OccurrenceList.ofList xs
    let R := Moments.OccurrenceList.ofList ys
    have fold (gs : List (Search.Terminal.Group (Search.Terminal.TaggedID L R)))
        (acc : Comp (SearchResult B × ℕ))
        (ha : ∀ s ∈ acc.value.support, s.1.stop ≠ some e) :
        ∀ o ∈ (gs.foldl (fun acc g => acc.bind fun (v,left) =>
            if v.stop.isSome then Comp.pure (v,left) else
            let l := (Search.Terminal.leftIds g).length
            let r := (Search.Terminal.rightIds g).length
            let fee := overhead n (inputSize B)
            let H := Search.Terminal.threshold n
            let setup := (if l+r ≤ H then 1+l*r else 1+2^n+l+r) * fee
            match guardWork left setup with
            | .error i => costed 3 (⟨v.best,some i⟩,0)
            | .ok rem =>
              let pairs := Search.Terminal.groupReports L R (inside d.ell) H g
              let vals := pairs.map (fun ij => (L.value ij.1,R.value ij.2))
              Comp.pay setup (mapC (fun out => (out,rem - pairs.length * fee))
                (terminalScan fee vals rem v.best))) acc).value.support,
          o.1.stop ≠ some e := by
      induction gs generalizing acc with
      | nil => exact ha
      | cons g gs ih =>
        apply ih
        intro o ho
        simp only [Comp.value_bind, PMF.mem_support_bind_iff] at ho
        obtain ⟨⟨v,left⟩, hv, ho⟩ := ho
        dsimp only at ho
        split at ho
        · rw [Comp.value_pure, PMF.mem_support_pure_iff] at ho
          subst o
          exact ha _ hv
        · split at ho
          · rename_i i hi
            rw [costed_value, PMF.mem_support_pure_iff] at ho
            subst o
            intro h
            exact guardWork_ne_error _ _ he (hi.trans (congrArg Except.error (Option.some.inj h)))
          · rw [Comp.value_pay, value_mapC] at ho
            obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
            exact terminalScan_stop _ _ _ _ e he _ hr
    exact fold _ _ (by simp) (out', spent) ho'

end LinftySVP.Layered.Main.StopProbability
