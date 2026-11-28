import LinftySVP.Layered.Main.Obligations
import LinftySVP.Algorithm.TimeCap

noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Structured Model Preprocessing.ClosureB07Polynomial
open scoped Classical ENNReal

variable (O : Obligations)

include O in
private theorem tree_moments : TreeMoments := by
  intro n d hn hd k hk
  induction k with
  | zero => exact O.leafMoments n d hn hd
  | succ k ih => exact O.mergeMoments O.boxPeriodization O.quotientUniform n d hn hd k hk (ih (by omega))

private theorem resource_loss : LossAt O.image.reduction .resource O.image.cutoff.value := by
  have geom := gridGeometry_of_span _ O.gammaSpan O.reductionGeometry
  have hi := O.listLoss _ O.reductionGeometry geom (tree_moments O) O.cappedTree
  have hj := O.workLoss _ O.reductionGeometry geom (tree_moments O) O.cappedTree
  intro a ha
  let μ := (basic O.image.reduction a.B a.valid).value.toOuterMeasure
  have sub : bad a.B a.valid .resource ⊆ Interrupted a .list ∪ Interrupted a .work := by
    rintro s ⟨v,hv,he,hp,hg,hs|hs⟩
    · exact Or.inl ⟨v,hv,he,hp,hg,hs⟩
    · exact Or.inr ⟨v,hv,he,hp,hg,hs⟩
  calc
    _ ≤ μ (Interrupted a .list ∪ Interrupted a .work) := μ.mono sub
    _ ≤ _ + _ := MeasureTheory.measure_union_le (μ := μ) _ _
    _ ≤ 1/36 + 1/36 := add_le_add (hi a ha) (hj a ha)
    _ = 1/18 := by
      rw [show (1/36 : ℝ≥0∞) = ENNReal.ofReal (1/36 : ℝ) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),show (1/36+1/36 : ℝ) = 1/18 by norm_num,
        ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num

private theorem basic_success (a : Input) (hn : O.image.cutoff.value ≤ a.n) :
    (2/3 : ℝ≥0∞) ≤ (basic O.image.reduction a.B a.valid).value.toOuterMeasure (good a.B) := by
  have geom := gridGeometry_of_span _ O.gammaSpan O.reductionGeometry
  apply LinftySVP.Main.basic_run_success_of_six_errors _ _ (bad a.B a.valid)
    (O.cover _ O.reductionGeometry geom a)
  intro i
  have losses : ∀ j, LossAt O.image.reduction j O.image.cutoff.value := by
    intro j
    cases j with
    | prime => exact O.primeLoss O.weakPrimeDensity (compositeAcceptance_of_card O.millerRabinError) _ O.reductionGeometry
    | superlattice => exact O.superlatticeLoss O.cubeMinkowski O.euclideanTransference O.boxPeriodization O.gammaSpan _ O.reductionGeometry
    | midpoint => exact O.midpointLoss O.boxPeriodization _ O.reductionGeometry geom O.quotientUniform
    | extraction => exact O.extractionLoss O.boxPeriodization _ O.reductionGeometry geom (tree_moments O) O.cappedTree
    | resource => exact resource_loss O
    | finiteRandom => exact O.finiteRandomLoss _ O.reductionGeometry
  exact losses i a hn

private def sample (k : Reduction) (a : Input) :=
  (basic k a.B a.valid).value.map (fun s => some s.best)

private theorem repeated_law (k : Reduction) (a : Input) (r : ℕ) :
    (repeatBasic k a.B a.valid r).value =
      Amplification.amplifiedLaw (sample k a) (initial a.B a.valid) r := by
  induction r with
  | zero => exact Comp.value_pure _
  | succ r ih =>
    simp only [repeatBasic,Comp.value_bind,costed,Comp.value_pay,Comp.value_pure,ih]
    change _ = (Amplification.amplifiedLaw (sample k a) (initial a.B a.valid) r).bind
      (fun b => ((basic k a.B a.valid).value.map (fun o => some o.best)).map (Amplification.updateCandidate b))
    simp only [PMF.map,Function.comp_def,PMF.bind_bind,PMF.pure_bind,prefer]

/-- The stronger independent repetition estimate on the actual counted model. -/
theorem amplified_failure (a : Input) (hn : O.image.cutoff.value ≤ a.n) :
    (amplified O.image.reduction a.B a.valid).value.toOuterMeasure
      {v | ¬ IsShortestInfinity a.B v.val} ≤ ((3 : ℝ≥0∞)⁻¹)^Amplification.repetitions a.n := by
  unfold amplified
  rw [repeated_law]
  apply Amplification.amplified_failure_le
  rw [sample,PMF.toOuterMeasure_map_apply]
  exact basic_success O a hn

private theorem solution_success (a : Input) :
    (2/3 : ℝ≥0∞) ≤ (solve O.image.reduction O.image.smallSolver
      a.B a.valid).value.toOuterMeasure {v | IsShortestInfinity a.B v.val} := by
  rw [solve,Comp.value_pay]
  split_ifs with hn
  · have h : (small O.image.smallSolver a.B a.valid hn).value.toOuterMeasure
        {v | IsShortestInfinity a.B v.val} = 1 := by
      apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
      intro b hb
      simp only [small,costed_value,PMF.mem_support_pure_iff] at hb
      rw [hb]; exact O.smallCorrect a.B a.valid hn
    rw [h,← Amplification.two_thirds_add_one_third]; exact le_self_add
  · apply LinftySVP.Main.success_two_thirds
    apply (amplified_failure O a (by omega)).trans
    have h : (3 : ℝ≥0∞)⁻¹ ≤ 1 := by norm_num
    simpa only [pow_one,one_div] using pow_le_pow_right_of_le_one' h (Amplification.repetitions_pos a.valid.1)

private theorem Job.weaken {red : Reduction} {a : Input} {K J : ℕ} (j : Job a)
    (h : j.fits red a K) (le : K ≤ J) : j.fits red a J := by
  cases j <;> exact fun z hz => (h z hz).trans le

private theorem overhead_poly : Poly Input.X (fun a => overhead a.n a.S) :=
  (Poly.constant (10^60)).mul (Poly.argument.pow 128)

private theorem reduction_phase : PhaseCost O.image.reduction .reduction := by
  obtain ⟨C,k,h⟩ := O.reductionCost
  have e : Exp Input.n Input.X (fun a => exponentialPolyBound C k a.n a.S) := ⟨C,k,fun _ => le_rfl⟩
  obtain ⟨D,d,all⟩ := (e.add Input.positive (Exp.ofPoly (Poly.constant 1))).add Input.positive (Exp.ofPoly overhead_poly)
  refine ⟨D,d,?_⟩
  intro a ell he job kind reach
  cases job <;> try cases kind
  rename_i v g
  obtain ⟨eqn,hg⟩ := reach
  subst v
  let K := exponentialPolyBound C k a.n a.S
  have red : (reduced O.image.reduction g.basis).OpsLe (K+1) := by
    unfold reduced
    split_ifs with valid
    · intro o ho; exact (Comp.opsLe_pay_pure _ _ o ho).trans ((h a ell he g hg valid).trans (Nat.le_add_right ..))
    · intro o ho; exact (Comp.opsLe_pay_pure _ _ o ho).trans (Nat.le_add_left ..)
  have phase : (preprocess O.image.reduction a.S ell g).OpsLe (K+1+overhead a.n a.S) :=
    Comp.opsLe_bind red (fun x _ => Comp.opsLe_pay_pure _ _)
  exact fun z hz => (phase z hz).trans (all a)

private abbrev reduced_widths := O.reducedWordsBound O.gammaWordsBound _ O.reductionGeometry
private abbrev node_widths := O.nodeWordsBound _ O.reductionGeometry O.gammaSpan (reduced_widths O)
private abbrev list_widths := O.listWordsBound _ O.reductionGeometry (node_widths O)
private abbrev report_widths := O.reportWordsBound _ O.reductionGeometry (list_widths O)

private theorem common_cost : ∃ C k : ℕ, ∀ (a : Input) (ell : ℚ), ell ∈ scaleGrid a.B a.valid.1 →
    ∀ j : Job a, j.reached O.image.reduction a ell → j.fits O.image.reduction a (exponentialPolyBound C k a.n a.S) := by
  have bounds : ∀ i, PhaseCost O.image.reduction i := by
    intro i; cases i with
    | prime => exact O.primeCost _ O.reductionGeometry | gamma => exact O.gammaCost _ O.reductionGeometry
    | reduction => exact reduction_phase O
    | grid => exact O.gridCost _ O.reductionGeometry (reduced_widths O)
    | tree => exact O.treeCost _ O.reductionGeometry (node_widths O) (list_widths O)
    | terminal => exact O.terminalCost _ O.reductionGeometry (report_widths O)
  let C := fun i => (bounds i).choose
  let k := fun i => (bounds i).choose_spec.choose
  refine ⟨Finset.univ.sup C,Finset.univ.sup k,fun a ell he j hj => ?_⟩
  apply j.weaken ((bounds j.kind).choose_spec.choose_spec a ell he j rfl hj)
  apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (Finset.le_sup (f := C) (Finset.mem_univ j.kind)))
    (Nat.pow_le_pow_right a.positive (Finset.le_sup (f := k) (Finset.mem_univ j.kind)))

private theorem pure_ops {α} (a : α) (K : ℕ) : (Comp.pure a).OpsLe K := by
  intro o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho; exact Nat.zero_le _
private theorem map_ops {α β} {c : Comp α} (f : α → β) {K} (h : c.OpsLe K) : (mapC f c).OpsLe K := by
  unfold mapC
  simpa only [Nat.add_zero] using Comp.opsLe_bind h (fun a _ => pure_ops (f a) 0)
private theorem bind_answer {α β} {c : Comp (Answer α)} {f : Answer α → Comp β} {I J}
    (hc : c.OpsLe I) (fail : ∀ e, (f (.error e)).OpsLe J)
    (ok : ∀ x, Except.ok x ∈ c.value.support → (f (.ok x)).OpsLe J) : (c.bind f).OpsLe (I+J) := by
  apply Comp.opsLe_bind hc
  rintro (e|x) hx
  · exact fail e
  · exact ok x hx

private theorem trial_ops (red : Reduction) (a : Input) (ell : ℚ) (b : Candidate a.B) (K : ℕ)
    (jobs : ∀ j : Job a, j.reached red a ell → j.fits red a K) : (trial red ell b).OpsLe (7*K) := by
  rw [show 7*K = K+(K+(K+(K+(K+(K+K))))) by omega]
  unfold trial
  apply bind_answer (jobs (.prime ell) rfl)
  · intro e; exact pure_ops _ _
  intro p hp
  apply bind_answer (jobs (.gamma p) hp)
  · intro e; exact pure_ops _ _
  intro g hg
  have ga : GammaAt a ell g := ⟨p,hp,hg⟩
  apply bind_answer (jobs (.reduction ell g) ⟨rfl,ga⟩)
  · intro e; exact pure_ops _ _
  intro g' hg'
  have re : ReducedAt red a ell g' := ⟨g,ga,hg'⟩
  apply bind_answer (jobs (.grid ell g') ⟨rfl,re⟩)
  · intro e; exact pure_ops _ _
  rintro ⟨d,z⟩ hz
  have ro : RootAt red a ell d z := ⟨g',re,hz⟩
  apply bind_answer (jobs (.tree d z) ro)
  · intro e; exact pure_ops _ _
  intro xs hxs
  apply bind_answer (jobs (.tree d z) ro)
  · intro e; exact pure_ops _ _
  intro ys hys
  exact map_ops _ (jobs (.terminal d z xs ys b) ⟨ro,hxs,hys⟩)

private theorem fold_ops {α β} (f : α → β → Comp α) (xs : List β) (K M : ℕ) (start : Comp α)
    (h : ∀ x ∈ xs, ∀ a, (f a x).OpsLe K) (hs : start.OpsLe M) :
    (xs.foldl (fun (acc : Comp α) x => acc.bind fun v => f v x) start).OpsLe (M+xs.length*K) := by
  induction xs generalizing M start with
  | nil => simpa using hs
  | cons x xs ih =>
    have u := Comp.opsLe_bind hs (fun a _ => h x (by simp) a)
    simpa only [List.foldl_cons,List.length_cons,Nat.add_mul,one_mul,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using ih (M+K) _ (fun y hy => h y (by simp [hy])) u

private def basicBudget (a : Input) (K : ℕ) :=
  (scaleGrid a.B a.valid.1).length * (packetGlue a.n a.S+7*K)
private theorem basic_ops (red : Reduction) (a : Input) (K : ℕ)
    (jobs : ∀ ell ∈ scaleGrid a.B a.valid.1, ∀ j : Job a, j.reached red a ell → j.fits red a K) :
    (basic red a.B a.valid).OpsLe (basicBudget a K) := by
  unfold basic basicBudget
  rw [← Nat.zero_add ((scaleGrid ..).length * _)]
  apply fold_ops
  · intro ell he s
    apply Comp.opsLe_pay
    exact map_ops _ (trial_ops red a ell s.best K (jobs ell he))
  · exact pure_ops _ _

private theorem repeated_ops (red : Reduction) (a : Input) (B : ℕ) (h : (basic red a.B a.valid).OpsLe B)
    (r : ℕ) : (repeatBasic red a.B a.valid r).OpsLe (r*(B+2*overhead a.n a.S)) := by
  induction r with
  | zero => exact pure_ops _ _
  | succ r ih =>
    rw [Nat.succ_mul]
    exact Comp.opsLe_bind ih fun _ _ => Comp.opsLe_bind h fun _ _ => Comp.opsLe_pay_pure _ _

private theorem solve_cost : ∃ C k : ℕ, ∀ a : Input,
    (solve O.image.reduction O.image.smallSolver a.B a.valid).OpsLe
      (exponentialPolyBound C k a.n a.S) := by
  obtain ⟨C,k,jobs⟩ := common_cost O
  obtain ⟨D,d,sm⟩ := O.smallCost
  let K := fun a : Input => exponentialPolyBound C k a.n a.S
  have ek : Exp Input.n Input.X K := ⟨C,k,fun _ => le_rfl⟩
  have es : Exp Input.n Input.X (fun a => exponentialPolyBound D d a.n a.S) := ⟨D,d,fun _ => le_rfl⟩
  have counts := scaleCount_poly.mono scales_length
  have eb : Exp Input.n Input.X (fun a => basicBudget a (K a)) := by
    have packed : Exp Input.n Input.X (fun a => (4*a.n+16)*Lcap a.n) := by
      apply cap_growth.mono
      intro a
      have h := list_capacity a.n a.S
      have pages := Nat.le_mul_of_pos_left (page a.n a.S) (by omega : 0 < treeDepth a.n+100)
      unfold cap; omega
    have glue := (Exp.ofPoly (n := Input.n) overhead_poly).add Input.positive (packed.mulPoly overhead_poly)
    have seven : Exp Input.n Input.X (fun a => 7*K a) :=
      (ek.mulPoly (Poly.constant 7)).mono (fun a => (Nat.mul_comm 7 (K a)).le)
    have phase : Exp Input.n Input.X (fun a => packetGlue a.n a.S + 7*K a) := glue.add Input.positive seven
    exact (phase.mulPoly counts).mono (fun a => (Nat.mul_comm (scaleGrid a.B a.valid.1).length _).le)
  have ndim : Poly Input.X Input.n := Poly.argument.mono (fun a => show a.n ≤ a.X by unfold Input.X; omega)
  have reps : Poly Input.X (fun a => Amplification.repetitions a.n) :=
    ((Poly.constant 2).mul ((ndim.add Input.positive (Poly.constant 2)).pow 2)).mono
      (fun a => Amplification.repetitions_le a.n)
  have round := eb.add Input.positive (Exp.ofPoly ((Poly.constant 2).mul overhead_poly))
  have large := round.mulPoly reps
  obtain ⟨C',k',total⟩ := (Exp.ofPoly (n := Input.n) overhead_poly).add Input.positive (large.add Input.positive es)
  refine ⟨C',k',fun a => ?_⟩
  have h := total a
  change overhead a.n a.S + ((basicBudget a (K a)+2*overhead a.n a.S)*Amplification.repetitions a.n +
    exponentialPolyBound D d a.n a.S) ≤ exponentialPolyBound C' k' a.n a.S at h
  let J := (basicBudget a (K a)+2*overhead a.n a.S)*Amplification.repetitions a.n
  have bound : (solve O.image.reduction O.image.smallSolver a.B a.valid).OpsLe
      (overhead a.n a.S + (J+exponentialPolyBound D d a.n a.S)) := by
    unfold solve
    apply Comp.opsLe_pay
    split_ifs with ha
    · intro z hz
      exact (Comp.opsLe_pay_pure _ _ z hz).trans ((sm a ha).trans (Nat.le_add_left ..))
    · have b := basic_ops O.image.reduction a (K a) (jobs a)
      have t := repeated_ops O.image.reduction a _ b (Amplification.repetitions a.n)
      have rev : Amplification.repetitions a.n*(basicBudget a (K a)+2*overhead a.n a.S) = J := Nat.mul_comm .. 
      exact fun z hz => (t z hz).trans (rev.le.trans (Nat.le_add_right ..))
  exact fun z hz => (bound z hz).trans h

private theorem dispatch_refines : O.image.RefinesAtS O.certificates .dispatch := by
  let instantiate {P} (f : O.image.ForSpecs P) := f _ _ O.reductionGeometry O.smallCorrect
  let call (site) := O.image.assembleS O.certificates _ _ O.reductionGeometry O.smallCorrect site (instantiate O.adapters site)
  have geom := gridGeometry_of_span _ O.gammaSpan O.reductionGeometry
  have nw := node_widths O
  have lw := list_widths O
  have rw' := report_widths O
  have gr := instantiate O.grid O.gammaSpan geom (reduced_widths O) nw
  have guard := instantiate O.guard
  have cand := instantiate O.candidate
  have leaf := instantiate O.leaf geom nw (call .leafLimit guard)
  have merge := instantiate O.merge geom lw (call .mergeBudget guard) (call .mergeLimit guard)
  have tree := instantiate O.build geom nw lw (call .offset gr) (call .leaf leaf) (call .merge merge)
  have term := instantiate O.terminal geom rw' (call .reportBudget guard) (call .reportUpdate cand)
  have pre := instantiate O.preprocess O.gammaSpan O.gammaWordsBound (reduced_widths O) (call .reduction O.reduceBasis)
  have basic := instantiate O.basic O.gammaSpan geom O.gammaWordsBound (reduced_widths O) nw lw rw'
    (call .prime (instantiate O.prime)) (call .gamma (instantiate O.gamma O.gammaWordsBound))
    (call .preprocess pre) (call .root gr) (call .firstTree tree) (call .secondTree tree) (call .terminal term)
  have amp := instantiate O.amplify (call .round basic) (call .roundUpdate cand)
  exact instantiate O.dispatch (call .largeSolver amp) (call .smallSolver O.exactSmall)

private abbrev L (O : Obligations) := O.image.limit
private abbrev solution (O : Obligations) (a : Input) :=
  solve O.image.reduction O.image.smallSolver a.B a.valid
private abbrev pipeline (O : Obligations) (a : Input) :=
  O.image.pipelineS O.certificates a O.reductionGeometry O.smallCorrect (O.parse _ _ O.reductionGeometry O.smallCorrect)
    (O.parameters _ _ O.reductionGeometry O.smallCorrect) (O.candidate _ _ O.reductionGeometry O.smallCorrect)
    (dispatch_refines O) (O.write _ _ O.reductionGeometry O.smallCorrect)

private abbrev experiment (O : Obligations) (a : Input) := O.image.experiment a
private theorem experiment_value (a : Input) : (experiment O a).value =
    (solution O a).value.map (fun v => some v.val) := by
  simp only [experiment,Image.experiment,Model.parse,configure,mapC,costed,Comp.value_bind,
    Comp.value_pay,Comp.value_pure,PMF.pure_bind,PMF.map,Function.comp_def,solution]

private theorem experiment_cost : ∃ C k : ℕ, ∀ a : Input,
    (experiment O a).OpsLe (exponentialPolyBound C k a.n a.S) := by
  obtain ⟨C,k,hs⟩ := solve_cost O
  have sol : Exp Input.n Input.X (fun a => exponentialPolyBound C k a.n a.S) := ⟨C,k,fun _ => le_rfl⟩
  have ndim : Poly Input.X Input.n := Poly.argument.mono (fun a => show a.n ≤ a.X by unfold Input.X; omega)
  have input : Poly Input.X Input.S := Poly.argument.mono (fun a => show a.S ≤ a.X by unfold Input.X; omega)
  have encoded := ndim.mul (((Poly.constant 6).mul input).add Input.positive (Poly.constant 7))
  let cost := Exp.ofPoly (n := Input.n) overhead_poly
  have h := cost.add Input.positive (cost.add Input.positive (cost.add Input.positive
    (sol.add Input.positive (Exp.ofPoly (overhead_poly.add Input.positive encoded)))))
  obtain ⟨D,d,hd⟩ := h
  refine ⟨D,d,fun a z hz => ?_⟩
  apply le_trans _ (hd a)
  exact (Comp.opsLe_bind (map_ops _ (Comp.opsLe_pay_pure _ _)) (fun _ _ =>
    Comp.opsLe_bind (map_ops _ (Comp.opsLe_pay_pure _ _)) (fun _ _ =>
    Comp.opsLe_bind (Comp.opsLe_pay_pure _ _) (fun _ _ => Comp.opsLe_bind (hs a) (fun v hv =>
    show (costed _ (some v.val)).OpsLe _ from fun o ho =>
      (Comp.opsLe_pay_pure _ _ o ho).trans (Nat.add_le_add_left (solve_encoding _ _ O.smallCorrect a.B a.valid v hv) _)))))) z hz

/-- Dense/read prefixes for every finite observation, including a caller still
in a tree, an aborted scale, and the halted suffix. -/
theorem original_prefix (a : Input) (fuel : ℕ) :
    let s := init (loadBits (encodeBasis a.B))
    let e := (rootWindow a).env (L O)
    LinkedBounds.PrefixBounds (program O) s fuel e.cells e.width ∧
      WordRAM.Compiler.SourceBounds (program O) (WordRAM.Source.normalize (program O) s) fuel e.cells e.width := by
  let top := pipeline O a
  have pf := standalone_prefix (top.refines.prefix ()) (init (loadBits (encodeBasis a.B))) (raw_initial a)
    (top.refines.valid () _ (holds_left (raw_initial a))) rfl rfl (Nat.le_max_left ..) fuel
  exact ⟨pf,sourceBounds_of_dense pf (initial_dense a)⟩

private theorem public_run (a : Input) (K fuel : ℕ) (ops : (experiment O a).OpsLe K)
    (enough : (rootWindow a).unit (L O)*K+2 ≤ fuel) :
    (∀ t ∈ (execute (program O) (encodeBasis a.B) fuel).support,
      t.halted = true ∧ t.time ≤ fuel ∧ LegalOutput a.B t.mem) ∧
      (2/3 : ℝ≥0∞) ≤ successProb a.B (program O) (encodeBasis a.B) fuel := by
  let top := pipeline O a
  let s := init (loadBits (encodeBasis a.B))
  let old := top.certificate.exec.bound s+1
  let T := (rootWindow a).unit (L O)*K+1
  have r := top.refines.run () s emp old K (raw_initial a) rfl rfl (Nat.le_max_left ..) le_rfl ops
  let P := program O
  have ht (t) (h : t ∈ (run P old s).support) : t.halted = true ∧ t.time ≤ s.time+T := by
    have out := r.2.2.2 t h
    exact ⟨out.1,out.2.2.1⟩
  have eqn : run P fuel s = run P old s := by
    have e := run_timeCap_eq P s old (fuel-1) (fun t h =>
      ⟨(ht t h).1,(ht t h).2.trans (Nat.add_le_add_left (show T ≤ fuel-1 by dsimp [T]; omega) _)⟩)
    rwa [show fuel-1+1 = fuel by omega] at e
  have actual : execute P (encodeBasis a.B) fuel = run P old s := eqn
  have law : (execute P (encodeBasis a.B) fuel).map (fun t => decodeOutput a.n t.mem) =
      (solution O a).value.map (fun v => some v.val) := by rw [actual]; exact r.1.trans (experiment_value O a)
  have halt (t) (h : t ∈ (execute P (encodeBasis a.B) fuel).support) := ht t (actual ▸ h)
  constructor
  · intro t h
    have hc := halt t h
    have hd : decodeOutput a.n t.mem ∈ ((solution O a).value.map (fun v => some v.val)).support := by
      rw [← law]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨t,h,rfl⟩
    obtain ⟨v,_,hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hd
    exact ⟨hc.1,(show t.time ≤ T by simpa only [s,init,FasterSVP.RAM.init,Nat.zero_add] using hc.2).trans (by dsimp [T]; omega),v.val,hv.symm,v.property⟩
  · have observed : decodedOutputLaw a.n P (encodeBasis a.B) fuel =
        (solution O a).value.map (fun v => some v.val) := by
      apply Eq.trans _ law
      apply bind_congr_support
      intro t h
      simp [observedOutput,(halt t h).1]
    change (2/3 : ℝ≥0∞) ≤ (decodedOutputLaw a.n P _ _).toOuterMeasure _
    rw [observed,PMF.toOuterMeasure_map_apply]
    simpa only [Set.preimage_ofPred_eq,Option.some.injEq,exists_eq_left'] using solution_success O a

/-- Theorem 1.1, conditional precisely on the component and paper ledger.
The public space theorem supplies sparse peak from charged time. -/
theorem main_of_obligations (O : Obligations) : InfinitySVPSpec (program O) := by
  obtain ⟨C,k,ops⟩ := experiment_cost O
  have count : Exp Input.n Input.X (fun a => exponentialPolyBound C k a.n a.S) := ⟨C,k,fun _ => le_rfl⟩
  obtain ⟨D,d,ht⟩ := ((count.mulPoly (rootUnit_poly (L O))).add Input.positive (Exp.ofPoly (Poly.constant 2)))
  have runs (a : Input) := public_run O a _ (exponentialPolyBound (max 1 D) d a.n a.S) (ops a) (by
    have h := ht a
    change exponentialPolyBound C k a.n a.S * (rootWindow a).unit (L O)+2 ≤ exponentialPolyBound D d a.n a.S at h
    rw [Nat.mul_comm] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_right 1 D))))
  exact infinitySVPSpec_of_halt_legal_time_success (program O) (max 1 D) d (Nat.le_max_left ..)
    (fun n B hb => (runs ⟨n,B,hb⟩).1) (fun n B hb => (runs ⟨n,B,hb⟩).2)

end LinftySVP.Layered.Main
