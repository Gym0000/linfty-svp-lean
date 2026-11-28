import LinftySVP.Layered.Enumeration.Impl.Basic.StagePaths

/-! Counted machine model of `basicText` in Enumeration:
1. `shadowBest_incumbent` and `fold_push_rows_length` for loop invariants;
2. `opRunE_value`: exact coupling of `(best, journal)` with `basicReportsFrom`;
3. `opRunE_opsLe`: worst-case operation bound `≤ p.basicFee a` from `ResourceBounds`
   and `Covers p basicNeed`;
4. `opRunE_dominates`: `Dominates` against `budgeted (p.basicFee a) ...`. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Basic

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model
open Main.Impl.Basic
open Implementation (rationalInfNorm)
open scoped Classical

/-! ## Incumbent and journal-row invariants -/

theorem shadowBest_norm {n : ℕ} {B : RationalBasis n} (b : Candidate B)
    (ps : List (ReportOccurrence n)) :
    infNorm (shadowBest b ps).val ≤ infNorm b.val := by
  induction ps generalizing b with
  | nil => exact le_rfl
  | cons p ps ih => exact (ih (update b p.diff)).trans (update_norm b p.diff)

theorem shadowBest_incumbent {a : Input} {b : Candidate a.B} (hb : incumbent a b)
    (ps : List (ReportOccurrence a.n)) : incumbent a (shadowBest b ps) :=
  (shadowBest_norm b ps).trans hb

theorem push_rows_length {n : ℕ} (B : RationalBasis n) (j : Journal n) (v : Enumeration.Vec n) :
    (j.push B v).rows.length ≤ j.rows.length + 1 := by
  unfold Journal.push
  cases checked B v with
  | none => simp
  | some c =>
    by_cases h1 : rationalInfNorm c.val < j.rho
    · simp [h1]
    · by_cases h2 : rationalInfNorm c.val = j.rho <;> simp [h1, h2]

theorem fold_push_rows_length {n : ℕ} (B : RationalBasis n) (os : List (ReportOccurrence n))
    (j : Journal n) :
    (os.foldl (fun acc o => acc.push B o.diff) j).rows.length ≤ j.rows.length + os.length := by
  induction os generalizing j with
  | nil => simp
  | cons o os ih =>
    have h1 := ih (j.push B o.diff)
    have h2 := push_rows_length B j o.diff
    simp only [List.foldl_cons, List.length_cons]
    omega

/-! ## Machine model of one trial, scale loop, and full `basicText` -/

abbrev BJ (a : Input) := Candidate a.B × Journal a.n

def ecosts (a : Input) : Costs :=
  let g := eprepCost a + erecvCost a + 13
  ⟨g, g, g, g, g, g, g⟩

def termTotalCost (p : Prices) (a : Input) (cTerm : ℕ) (t : TerminalTrace a.n) : ℕ :=
  cTerm + (t.ops + (1 + t.processed.length) * (3 * p.callback.atInput a) + packetGlue a.n a.S)

def stepBJ {n : ℕ} (B : RationalBasis n) (bj : Candidate B × Journal n)
    (obs : TrialObservation n) : Candidate B × Journal n :=
  (shadowBest bj.1 obs.processed, obs.processed.foldl (fun acc o => acc.push B o.diff) bj.2)

def opTrialE (p : Prices) (r : Reduction) (a : Input) (c : Costs) (ell : ℚ)
    (bj : BJ a) : Comp (BJ a) :=
  opStage c.prime (primeSearch a.B ell) (fun q : ℕ => [(q : ℤ)]) (Comp.pay 0 (Comp.pure bj)) fun q =>
  opStage c.gamma (gamma a.B q) gammaWords (Comp.pay 0 (Comp.pure bj)) fun g =>
  opStage c.prep (preprocess r a.S ell g) gammaWords (Comp.pay 0 (Comp.pure bj)) fun g' =>
  opStage c.root (root a.B g' ell)
    (fun dz : GridData a.n × Enumeration.Vec a.n => gridWords dz.1 ++ wordsV dz.2)
    (Comp.pay 0 (Comp.pure bj)) fun dz =>
  opStage c.first (build a.S dz.1 (treeDepth a.n) dz.2) listWords
    (Comp.pay 0 (Comp.pure bj)) fun xs =>
  opStage c.second (build a.S dz.1 (treeDepth a.n) dz.2) listWords
    (Comp.pay 0 (Comp.pure bj)) fun ys =>
  let t := terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) dz.1 dz.2 xs ys
  Comp.pay (termTotalCost p a c.term t)
    (Comp.pure (shadowBest bj.1 t.processed, t.processed.foldl (fun acc o => acc.push a.B o.diff) bj.2))

def opLoopE (p : Prices) (r : Reduction) (a : Input) (c : Costs) (next : ℕ) :
    List ℚ → BJ a → Comp (BJ a)
  | [], bj => Comp.pay 3 (Comp.pure bj)
  | ell :: ls, bj =>
    Comp.pay 3 ((Comp.pay next (opTrialE p r a c ell bj)).bind (opLoopE p r a c next ls))

def opRunE (p : Prices) (r : Reduction) (a : Input) (c : Costs)
    (start next finish : ℕ) (j₀ : Journal a.n) : Comp (Finset (Enumeration.Vec a.n)) :=
  ((Comp.pay start (Comp.pure (initial a.B a.valid, j₀))).bind
    (opLoopE p r a c next (scaleGrid a.B a.valid.1))).bind fun bj =>
      Comp.pay finish (Comp.pure bj.2.active)

/-! ## Value law coupling with `basicReportsFrom` -/

private theorem opStage_value {α β : Type} (k : ℕ) (M : Comp (Answer α)) {enc : α → List ℤ}
    (inj : Function.Injective enc) (fail : Comp β) (ok : α → Comp β) :
    (opStage k M enc fail ok).value =
      M.value.bind fun
        | .error _ => fail.value
        | .ok x => (ok x).value := by
  rw [opStage_eq k M inj, Comp.value_pay, Comp.value_bind]
  congr 1
  funext v
  cases v <;> simp [Comp.value_pay]

private theorem answer_bind_map {α β γ : Type} (f : β → γ) (c : Comp (Answer α))
    (err₁ : Stop → PMF γ) (ok₁ : α → PMF γ)
    (k₂ : Answer α → Comp β)
    (he : ∀ e, err₁ e = (k₂ (.error e)).value.map f)
    (ho : ∀ x, ok₁ x = (k₂ (.ok x)).value.map f) :
    (c.value.bind fun | .error e => err₁ e | .ok x => ok₁ x) =
      (c.bind k₂).value.map f := by
  rw [Comp.value_bind, PMF.map_bind]
  congr 1
  funext v
  cases v with
  | error e => exact he e
  | ok x => exact ho x

theorem opTrialE_value (p : Prices) (r : Reduction) (a : Input) (c : Costs)
    (ell : ℚ) (bj : BJ a) :
    (opTrialE p r a c ell bj).value =
      (trialObservation r a.B ell).value.map (stepBJ a.B bj) := by
  unfold opTrialE trialObservation
  dsimp only
  rw [opStage_value _ _ (fun x y h => by simpa using h)]
  apply answer_bind_map (stepBJ a.B bj)
  · intro e; simp [Comp.value_pay, Comp.value_pure, PMF.pure_map, stepBJ, shadowBest]
  intro q
  rw [opStage_value _ _ gammaWords_injective]
  apply answer_bind_map (stepBJ a.B bj)
  · intro e; simp [Comp.value_pay, Comp.value_pure, PMF.pure_map, stepBJ, shadowBest]
  intro g
  rw [opStage_value _ _ gammaWords_injective]
  apply answer_bind_map (stepBJ a.B bj)
  · intro e; simp [Comp.value_pay, Comp.value_pure, PMF.pure_map, stepBJ, shadowBest]
  intro g'
  rw [opStage_value _ _ rootWords_injective]
  apply answer_bind_map (stepBJ a.B bj)
  · intro e; simp [Comp.value_pay, Comp.value_pure, PMF.pure_map, stepBJ, shadowBest]
  rintro ⟨d, z⟩
  rw [opStage_value _ _ listWords_injective]
  apply answer_bind_map (stepBJ a.B bj)
  · intro e; simp [Comp.value_pay, Comp.value_pure, PMF.pure_map, stepBJ, shadowBest]
  intro xs
  rw [opStage_value _ _ listWords_injective]
  apply answer_bind_map (stepBJ a.B bj)
  · intro e; simp [Comp.value_pay, Comp.value_pure, PMF.pure_map, stepBJ, shadowBest]
  intro ys
  simp [Comp.value_pay, Comp.value_pure, costed_value, PMF.pure_map, stepBJ]

private theorem loop_coupled (p : Prices) (r : Reduction) (a : Input) (c : Costs) (next : ℕ) :
    ∀ (ls : List ℚ) (acc : Comp (BasicReportResult a.B)) (lawJ : PMF (BJ a))
      (joint : PMF (BJ a × BasicReportResult a.B)),
      joint.map Prod.fst = lawJ →
      joint.map Prod.snd = acc.value →
      (∀ q ∈ joint.support, q.1.1 = q.2.best ∧ q.1.2.Agrees q.2.minima) →
      ∃ joint' : PMF (BJ a × BasicReportResult a.B),
        joint'.map Prod.fst = (lawJ.bind fun bj => (opLoopE p r a c next ls bj).value) ∧
        joint'.map Prod.snd = (ls.foldl (reportScaleStep r) acc).value ∧
        ∀ q ∈ joint'.support, q.1.1 = q.2.best ∧ q.1.2.Agrees q.2.minima
  | [], acc, lawJ, joint, h1, h2, hrel => by
    refine ⟨joint, ?_, h2, hrel⟩
    simp [opLoopE, Comp.value_pay, Comp.value_pure, h1]
  | ell :: ls, acc, lawJ, joint, h1, h2, hrel => by
    let stepJ : PMF (BJ a × BasicReportResult a.B) :=
      joint.bind fun q =>
        (trialObservation r a.B ell).value.map fun obs =>
          (stepBJ a.B q.1 obs, q.2.push (obs.finish q.2.best q.2.minima))
    have hstep1 : stepJ.map Prod.fst =
        lawJ.bind fun bj => (trialObservation r a.B ell).value.map (stepBJ a.B bj) := by
      simp only [stepJ, PMF.map_bind, PMF.map_comp, Function.comp_def, ← h1, PMF.bind_map]
    have hstep2 : stepJ.map Prod.snd = (reportScaleStep r acc ell).value := by
      simp only [stepJ, reportScaleStep, trialReports, Comp.value_bind, Comp.value_pay,
        value_mapC, PMF.map_bind, PMF.map_comp, Function.comp_def, ← h2, PMF.bind_map]
    have hstepRel : ∀ q' ∈ stepJ.support, q'.1.1 = q'.2.best ∧ q'.1.2.Agrees q'.2.minima := by
      intro q' hq'
      obtain ⟨q, hq, hm⟩ := (PMF.mem_support_bind_iff ..).mp hq'
      obtain ⟨obs, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
      obtain ⟨hbest, hag⟩ := hrel q hq
      refine ⟨by simp [stepBJ, BasicReportResult.push, TrialObservation.finish, hbest], ?_⟩
      simpa [stepBJ, BasicReportResult.push, TrialObservation.finish] using
        Journal.fold_agrees obs.processed q.1.2 q.2.minima hag
    obtain ⟨joint', hj1, hj2, hjRel⟩ := loop_coupled p r a c next ls
      (reportScaleStep r acc ell) (stepJ.map Prod.fst) stepJ rfl hstep2 hstepRel
    refine ⟨joint', ?_, hj2, hjRel⟩
    rw [hj1, hstep1, PMF.bind_bind]
    apply bind_congr_support
    intro bj _
    simp [opLoopE, Comp.value_pay, Comp.value_bind, opTrialE_value]

theorem opRunE_value (p : Prices) (r : Reduction) (a : Input) (c : Costs)
    (start next finish : ℕ) (j₀ : Journal a.n) (m : MinSet a.B) (hag : j₀.Agrees m) :
    (opRunE p r a c start next finish j₀).value =
      (basicReportsFrom r a.B a.valid m).value.map (fun s => s.minima.S) := by
  let b₀ := initial a.B a.valid
  let s₀ : BasicReportResult a.B := ⟨b₀, [], ∅, m⟩
  obtain ⟨joint, hj1, hj2, hjRel⟩ := loop_coupled p r a c next (scaleGrid a.B a.valid.1)
    (Comp.pure s₀) (PMF.pure (b₀, j₀)) (PMF.pure ((b₀, j₀), s₀))
    (by simp [PMF.pure_map]) (by simp [Comp.value_pure, PMF.pure_map])
    (by intro q hq; rw [PMF.mem_support_pure_iff] at hq; subst hq; exact ⟨rfl, hag⟩)
  have hlhs : (opRunE p r a c start next finish j₀).value =
      ((PMF.pure (b₀, j₀)).bind fun bj =>
        (opLoopE p r a c next (scaleGrid a.B a.valid.1) bj).value).map (fun bj => bj.2.active) := by
    simp only [opRunE, b₀, Comp.value_bind, Comp.value_pay, Comp.value_pure, PMF.pure_bind]
    rfl
  unfold basicReportsFrom
  rw [hlhs, ← hj1, ← hj2, PMF.map_comp, PMF.map_comp]
  change joint.bind _ = joint.bind _
  apply bind_congr_support
  intro q hq
  simp only [Function.comp_apply, (hjRel q hq).2.2.2]

/-! ## Operation count bounds and `Dominates` -/

private theorem opsLe_pure {α : Type} (x : α) : (Comp.pure x).OpsLe 0 := by
  rintro ⟨_, k⟩ hk
  obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hk)
  omega

private theorem opsLe_pay {α : Type} {c : Comp α} {d B : ℕ} (h : c.OpsLe B) :
    (Comp.pay d c).OpsLe (d + B) := by
  rintro ⟨y, k⟩ hk
  obtain ⟨_, i, j, hi, hj, rfl⟩ := (mem_bind_dist (Comp.tick d) (fun _ => c) y k).mp hk
  have hi' : i = d := by
    have := (PMF.mem_support_pure_iff ..).mp hi
    exact Prod.mk.inj this |>.2
  have hj' := h (y, j) hj
  omega

private theorem opsLe_bind {α β : Type} {c : Comp α} {f : α → Comp β} {A B : ℕ}
    (hc : c.OpsLe A) (hf : ∀ x ∈ c.value.support, (f x).OpsLe B) :
    (c.bind f).OpsLe (A + B) := by
  rintro ⟨y, k⟩ hk
  obtain ⟨x, i, j, hi, hj, rfl⟩ := (mem_bind_dist c f y k).mp hk
  have h1 := hc (x, i) hi
  have h2 := hf x ((PMF.mem_support_map_iff ..).mpr ⟨(x, i), hi, rfl⟩) (y, j) hj
  omega

private theorem opsLe_mono {α : Type} {c : Comp α} {A B : ℕ} (h : c.OpsLe A) (le : A ≤ B) :
    c.OpsLe B := fun z hz => (h z hz).trans le

private theorem opsLe_opStage {α β : Type} {k K B : ℕ} {M : Comp (Answer α)} {enc : α → List ℤ}
    (inj : Function.Injective enc) {fail : Comp β} {ok : α → Comp β}
    (hM : M.OpsLe K) (hFail : fail.OpsLe B)
    (hOk : ∀ x, Except.ok x ∈ M.value.support → (ok x).OpsLe B) :
    (opStage k M enc fail ok).OpsLe (k + K + 3 + B) := by
  rw [opStage_eq k M inj]
  refine opsLe_mono (opsLe_pay (opsLe_bind hM (B := 3 + B) ?_)) (by omega)
  intro v hv
  cases v with
  | error _ => exact opsLe_pay hFail
  | ok x => exact opsLe_mono (opsLe_pay (hOk x hv)) (by omega)

theorem caller_glue_le_packetGlue (a : Input) :
    7 * (eprepCost a + erecvCost a) ≤ packetGlue a.n a.S := by
  unfold packetGlue
  generalize h : overhead a.n a.S = O
  have square : 1 + a.n + a.n * a.n + a.S ≤ (a.n + a.S + 1) ^ 2 := by
    rw [pow_two, Nat.mul_add, Nat.mul_one]
    have products : a.n * a.n ≤ (a.n + a.S + 1) * (a.n + a.S) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have overheadBound : 2500 * (1 + a.n + a.n * a.n + a.S) ≤ O := by
    rw [← h]
    change _ ≤ 10 ^ 60 * (a.n + a.S + 1) ^ 128
    exact Nat.mul_le_mul (by decide : 2500 ≤ 10 ^ 60)
      (square.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have logBound : 448 * (a.n * Lcap a.n) ≤ (4 * a.n + 16) * Lcap a.n * O := by
    rw [Nat.mul_comm 448]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have counted : 7 * (eprepCost a + erecvCost a) ≤
      2500 * (1 + a.n + a.n * a.n + a.S) + 448 * (a.n * Lcap a.n) := by
    simp only [eprepCost, erecvCost, epayCap, payCap, gridLen, logCap, Nat.mul_assoc 2]
    omega
  exact counted.trans (Nat.add_le_add overheadBound logBound)

theorem basicNeed_bounds {p : Prices} (cov : Covers p basicNeed) (a : Input) :
    estartCost a + 3 + 65 ≤ p.callback.atInput a ∧ 39 ≤ p.callback.atInput a := by
  have hcov := cov a
  simp only [basicNeed, Polynomial.atInput, Input.X, pow_one] at hcov ⊢
  unfold estartCost
  exact ⟨by omega, by omega⟩

def basicStepBound (p : Prices) (a : Input) (K : ℕ) : ℕ :=
  7 * K + 2 * packetGlue a.n a.S + (1 + Wcap a.n a.S) * (3 * p.callback.atInput a) +
    7 * (enterOps + leaveOps) + p.callback.atInput a

theorem opTrialE_opsLe {p : Prices} {r : Reduction} {a : Input} {K : ℕ} {ell : ℚ}
    (_cov : Covers p basicNeed)
    (_he : ell ∈ scaleGrid a.B a.valid.1)
    (hjobs : ∀ j : Job a, j.reached r a ell → j.fits r a K) (bj : BJ a) :
    (opTrialE p r a (ecosts a) ell bj).OpsLe
      (7 * K + 2 * packetGlue a.n a.S + (1 + Wcap a.n a.S) * (3 * p.callback.atInput a) +
        7 * (enterOps + leaveOps) + 18) := by
  set cb := p.callback.atInput a
  let g := eprepCost a + erecvCost a + 13
  let tailB := fun m : ℕ => m * (g + K + 3) +
    (g + K + (1 + Wcap a.n a.S) * (3 * cb) + packetGlue a.n a.S)
  have fail0 : ∀ B, (Comp.pay 0 (Comp.pure bj)).OpsLe B := fun B =>
    opsLe_mono (opsLe_pay (opsLe_pure bj)) (by omega)
  have prime_inj : Function.Injective (fun q : ℕ => [(q : ℤ)]) := fun x y h => by simpa using h
  have h6 : (opTrialE p r a (ecosts a) ell bj).OpsLe (tailB 6) := by
    unfold opTrialE
    change (opStage g _ _ _ _).OpsLe (tailB 6)
    refine opsLe_mono (opsLe_opStage prime_inj (hjobs (.prime ell) rfl) (fail0 (tailB 5)) ?_)
      (by dsimp [tailB, ecosts, g]; omega)
    intro q hq
    refine opsLe_mono (opsLe_opStage gammaWords_injective (hjobs (.gamma q) hq) (fail0 (tailB 4)) ?_)
      (by dsimp [tailB, ecosts, g]; omega)
    intro gm hgm
    refine opsLe_mono (opsLe_opStage gammaWords_injective
      (hjobs (.reduction ell gm) ⟨rfl, q, hq, hgm⟩) (fail0 (tailB 3)) ?_)
      (by dsimp [tailB, ecosts, g]; omega)
    intro gm' hgm'
    refine opsLe_mono (opsLe_opStage rootWords_injective
      (hjobs (.grid ell gm') ⟨rfl, gm, ⟨q, hq, hgm⟩, hgm'⟩) (fail0 (tailB 2)) ?_)
      (by dsimp [tailB, ecosts, g]; omega)
    rintro ⟨d, z⟩ hdz
    have hroot : RootAt r a ell d z := ⟨gm', ⟨gm, ⟨q, hq, hgm⟩, hgm'⟩, hdz⟩
    refine opsLe_mono (opsLe_opStage listWords_injective
      (hjobs (.tree d z) hroot) (fail0 (tailB 1)) ?_)
      (by dsimp [tailB, ecosts, g]; omega)
    intro xs hxs
    refine opsLe_mono (opsLe_opStage listWords_injective
      (hjobs (.tree d z) hroot) (fail0 (tailB 0)) ?_)
      (by dsimp [tailB, ecosts, g]; omega)
    intro ys hys
    set t := terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) d z xs ys
    have hops : t.ops ≤ K := terminalTrace_ops_of_job d z xs ys bj.1
      (hjobs (.terminal d z xs ys bj.1) ⟨hroot, hxs, hys⟩)
    have hcnt : t.processed.length ≤ Wcap a.n a.S := terminalReportCount a d z xs ys
    have hmul : (1 + t.processed.length) * (3 * cb) ≤ (1 + Wcap a.n a.S) * (3 * cb) :=
      Nat.mul_le_mul_right _ (by omega)
    refine opsLe_mono (opsLe_pay (opsLe_pure _)) ?_
    dsimp only [tailB, termTotalCost, ecosts, g]
    change _ + (_ + (1 + t.processed.length) * (3 * cb) + _) + 0 ≤ _
    omega
  refine opsLe_mono h6 ?_
  have hglue := caller_glue_le_packetGlue a
  have hel : enterOps + leaveOps = 13 := rfl
  dsimp only [tailB, g]
  omega

private theorem opLoopE_opsLe {p : Prices} {r : Reduction} {a : Input} {K : ℕ}
    (cov : Covers p basicNeed) :
    ∀ (ls : List ℚ), (∀ ell ∈ ls, ell ∈ scaleGrid a.B a.valid.1) →
      (∀ ell ∈ scaleGrid a.B a.valid.1, ∀ j : Job a, j.reached r a ell → j.fits r a K) →
      ∀ bj : BJ a,
        (opLoopE p r a (ecosts a) 18 ls bj).OpsLe (3 + ls.length * basicStepBound p a K)
  | [], _, _, bj => by
    dsimp only [List.length_nil, Nat.zero_mul, Nat.add_zero, opLoopE]
    exact opsLe_mono (opsLe_pay (opsLe_pure bj)) (by omega)
  | ell :: ls, hsub, hjobs, bj => by
    have hcb := (basicNeed_bounds cov a).2
    have htrial := opTrialE_opsLe cov (hsub ell List.mem_cons_self) (hjobs ell (hsub ell List.mem_cons_self)) bj
    have hstep1 : (Comp.pay 18 (opTrialE p r a (ecosts a) ell bj)).OpsLe (basicStepBound p a K - 3) := by
      refine opsLe_mono (opsLe_pay htrial) ?_
      dsimp only [basicStepBound]; omega
    have hrec : ∀ bj' : BJ a, (opLoopE p r a (ecosts a) 18 ls bj').OpsLe (3 + ls.length * basicStepBound p a K) :=
      fun bj' => opLoopE_opsLe cov ls (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hjobs bj'
    have h3 : 3 ≤ basicStepBound p a K := by dsimp only [basicStepBound]; omega
    refine opsLe_mono (opsLe_pay (opsLe_bind hstep1 fun bj' _ => hrec bj')) ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem opRunE_opsLe {p : Prices} {base : Main.Obligations}
    (cov : Covers p basicNeed) (res : ResourceBounds p base) (a : Input) (j₀ : Journal a.n) :
    (opRunE p base.image.reduction a (ecosts a) (estartCost a) 18 65 j₀).OpsLe (p.basicFee a) := by
  obtain ⟨C, k, hbc⟩ := res.basic_cover
  have hbc_a := hbc a
  dsimp only at hbc_a
  generalize exponentialPolyBound C k a.n a.S = K at hbc_a
  obtain ⟨hjobs, hwork⟩ := hbc_a
  have hbw : p.basicWork a K =
      p.callback.atInput a + scaleCountBound a.n a.S * basicStepBound p a K := by
    unfold Prices.basicWork basicStepBound
    rfl
  rw [hbw] at hwork
  have houter := (basicNeed_bounds cov a).1
  have hloop := opLoopE_opsLe (K := K) cov (scaleGrid a.B a.valid.1) (fun _ h => h) hjobs
  have hmul : (scaleGrid a.B a.valid.1).length * basicStepBound p a K ≤
      scaleCountBound a.n a.S * basicStepBound p a K :=
    Nat.mul_le_mul_right _ (scales_length a)
  unfold opRunE
  refine opsLe_mono
    (opsLe_bind (opsLe_bind (opsLe_pay (opsLe_pure _)) (fun bj _ => hloop bj))
      (fun _ _ => opsLe_pay (opsLe_pure _))) ?_
  omega

theorem opRunE_dominates {p : Prices} {base : Main.Obligations}
    (cov : Covers p basicNeed) (res : ResourceBounds p base) (a : Input)
    (j₀ : Journal a.n) (m : MinSet a.B) (hag : j₀.Agrees m) :
    Dominates (opRunE p base.image.reduction a (ecosts a) (estartCost a) 18 65 j₀)
      (budgeted (p.basicFee a)
        ((basicReportsFrom base.image.reduction a.B a.valid m).value.map fun s => s.minima.S)) := by
  have hval := opRunE_value p base.image.reduction a (ecosts a) (estartCost a) 18 65 j₀ m hag
  refine ⟨hval.trans (budgeted_value _ _).symm, ?_⟩
  intro y k hk
  have hle : k ≤ p.basicFee a := (opRunE_opsLe cov res a j₀) (y, k) hk
  have hy : y ∈ (opRunE p base.image.reduction a (ecosts a) (estartCost a) 18 65 j₀).value.support :=
    (PMF.mem_support_map_iff ..).mpr ⟨(y, k), hk, rfl⟩
  rw [hval] at hy
  exact ⟨p.basicFee a, (PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩, hle⟩

end LinftySVP.Layered.Enumeration.Impl.Basic
