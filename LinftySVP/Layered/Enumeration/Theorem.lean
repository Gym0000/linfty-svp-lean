import LinftySVP.Layered.Enumeration.Obligations
import LinftySVP.Layered.Enumeration.Proofs.Cover
import LinftySVP.Layered.Enumeration.Proofs.Probability
import LinftySVP.Layered.Proofs.PhaseCostBasic

/-! From the collection loop to the public RAM specification. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model
open Preprocessing.ClosureB07Polynomial
open scoped ENNReal Classical

theorem collectRounds_exact (r : Reduction) (a : Input) (k : ℕ) :
    ∀ u ∈ (collectRounds r a k).value.support,
      u.1.Exact ({(initial a.B a.valid).val} ∪ u.2) := by
  induction k with
  | zero =>
    intro u hu
    simp only [collectRounds,Comp.value_pure,PMF.mem_support_pure_iff] at hu
    subst u
    simpa using MinSet.seed_exact (initial a.B a.valid)
  | succ k ih =>
    intro u hu
    rw [collectRounds,Comp.value_bind] at hu
    obtain ⟨prev,hp,hu⟩ := (PMF.mem_support_bind_iff ..).mp hu
    rw [value_mapC] at hu
    obtain ⟨st,hs,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    simpa only [Finset.union_assoc] using
      (basicReportsFrom_exact r a.valid prev.1 _ (ih prev hp) st hs).1

/-- Fresh report unions have exactly the marginal law of the persistent loop.
Previous minima can change its retained rows on this very execution. -/
theorem collectRounds_reports (r : Reduction) (a : Input) (k : ℕ) :
    (collectRounds r a k).value.map Prod.snd =
      (reportRounds (basicReports r a.B a.valid) BasicReportResult.reports k).value := by
  induction k with
  | zero => simp only [collectRounds,reportRounds,Comp.value_pure,PMF.pure_map]
  | succ k ih =>
    rw [collectRounds,Comp.value_bind,PMF.map_bind,reportRounds,Comp.value_bind,← ih,PMF.bind_map]
    apply bind_congr_support
    intro prev _
    have marginal := congrArg (fun (law : PMF (List (Visit a.n) × Finset (Vec a.n))) => law.map Prod.snd)
      (basic_report_marginal r a.B a.valid prev.1 (.seed (initial a.B a.valid)))
    simp only [PMF.map_comp] at marginal
    change (basicReportsFrom r a.B a.valid prev.1).value.map BasicReportResult.reports =
      (basicReports r a.B a.valid).value.map BasicReportResult.reports at marginal
    simp only [value_mapC,PMF.map_comp,Comp.value_bind,Comp.value_pure,Function.comp_apply]
    have step := congrArg (fun law : PMF (Finset (Vec a.n)) => law.map (fun seen => prev.2 ∪ seen)) marginal
    change (basicReportsFrom r a.B a.valid prev.1).value.map (fun s => prev.2 ∪ s.reports) =
      (basicReports r a.B a.valid).value.map (fun s => prev.2 ∪ s.reports)
    simpa only [PMF.map_comp,Function.comp_def] using step

private def Complete (a : Input) (s : Finset (Vec a.n)) := ∀ v, v ∈ s ↔ IsShortestInfinity a.B v

private theorem covered_minima (a : Input) (u : MinSet a.B × Finset (Vec a.n))
    (exactly : u.1.Exact ({(initial a.B a.valid).val} ∪ u.2))
    (hc : CoversShortest a.B u.2) : Complete a u.1.S := by
  have keep (x : Vec a.n) (hx : IsShortestInfinity a.B x) : x ∈ u.1.S :=
    u.1.shortest_mem exactly hx (Finset.mem_union_right _ (hc x hx))
  obtain ⟨v,hv⟩ := exists_isShortestInfinity a.B a.valid.1 a.valid.2
  intro x
  refine ⟨fun hx => ?_,keep x⟩
  apply isShortestInfinity_iff.mpr
  refine ⟨(u.1.legal x hx).1,(u.1.legal x hx).2,?_⟩
  rw [← hv.infNorm_eq_shortestLength,← Implementation.rationalInfNorm_cast,
    ← Implementation.rationalInfNorm_cast, u.1.atRadius x hx,u.1.atRadius v (keep v hv)]

private theorem large_complete (r : Reduction) (hr : ReductionSpec r) (a : Input) :
    (2 / 3 : ℝ≥0∞) ≤ ((collectRounds r a (a.n + 1)).value.map (fun u => u.1.S)).toOuterMeasure
      {s | Complete a s} := by
  let trial := basicReports r a.B a.valid
  have hit : ∀ x ∈ shortestSet a.B, (2/3 : ℝ≥0∞) ≤ trial.value.toOuterMeasure
      {u | x ∈ BasicReportResult.reports u} := by
    intro x hx
    simpa only [trial,reported] using (basic_report_success r hr a x hx)
  have cover : (2 / 3 : ℝ≥0∞) ≤ (reportRounds trial BasicReportResult.reports (a.n + 1)).value.toOuterMeasure
      {t | CoversShortest a.B t} :=
    reportRounds_cover_two_thirds a.B a.valid trial BasicReportResult.reports hit
  rw [← collectRounds_reports,PMF.toOuterMeasure_map_apply] at cover
  rw [PMF.toOuterMeasure_map_apply]
  apply cover.trans
  apply PMF.toOuterMeasure_mono
  exact fun u h => covered_minima a u (collectRounds_exact r a _ u h.2) h.1

/-- In rank one every lattice point is an integral multiple of the only
column. The two signs both attain its norm. -/
private theorem small_complete (a : Input) (lt : a.n < 2) : Complete a (smallSet a) := by
  rcases a with ⟨n,B,hb⟩
  change n < 2 at lt
  obtain rfl : n = 1 := by have := hb.1; omega
  let b := (column B hb 0).val
  have sel : (initial B hb).val = b := by
    obtain ⟨j,hj⟩ := initial_column B hb
    rw [hj,Subsingleton.elim j 0]
  have multiple (z : Fin 1 → ℤ) : latticeMap B z = (z 0 : ℚ) • b := by
    funext i
    simp [latticeMap_apply, Matrix.mulVec, dotProduct, b, column, mul_comm]
  have scalar (z : ℤ) : infNorm ((z : ℚ) • b) = (|z| : ℤ) * infNorm b := by
    simp [infNorm,norm_smul,Int.norm_eq_abs]
  have shortest : IsShortestInfinity B b := by
    refine ⟨(column B hb 0).property.1,(column B hb 0).property.2,?_⟩
    rintro w ⟨z,rfl⟩ nz
    change latticeMap B z ≠ 0 at nz
    change infNorm b ≤ infNorm (latticeMap B z)
    rw [multiple,scalar]
    have ne : z 0 ≠ 0 := by
      intro h
      apply nz
      rw [multiple,h]
      simp
    have lower : (1 : ℤ) ≤ |z 0| := Int.add_one_le_iff.mpr (abs_pos.mpr ne)
    exact le_mul_of_one_le_left (infNorm_nonneg _) (by exact_mod_cast lower)
  have neg : IsShortestInfinity B (-b) := ⟨neg_mem_lattice shortest.1,neg_ne_zero.mpr shortest.2.1,
    by simpa only [infNorm_neg] using shortest.2.2⟩
  intro x
  change x ∈ ({(initial B hb).val,-(initial B hb).val} : Finset _) ↔ _
  rw [sel]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  refine ⟨fun h => h.elim (fun e => e ▸ shortest) (fun e => e ▸ neg),fun hx => ?_⟩
  obtain ⟨z,hz⟩ := (mem_lattice_iff B x).mp hx.1
  have eqn := (multiple z).symm.trans hz
  have bound := hx.2.2 b shortest.1 shortest.2.1
  rw [← eqn,scalar] at bound
  have pos : 0 < infNorm b := lt_of_le_of_ne (infNorm_nonneg _)
    (Ne.symm (mt (infNorm_eq_zero_iff b).mp shortest.2.1))
  have le : (|z 0| : ℤ) ≤ 1 := by
    exact_mod_cast (le_of_mul_le_mul_right (bound.trans_eq (one_mul _).symm) pos)
  have ne : z 0 ≠ 0 := by intro h; apply hx.2.1; simpa [h] using eqn.symm
  have range := abs_le.mp le
  rcases (show z 0 = 1 ∨ z 0 = -1 by omega) with h|h
  · exact Or.inl (by simpa [h] using eqn.symm)
  · exact Or.inr (by simpa [h] using eqn.symm)

private theorem solve_complete (r : Reduction) (hr : ReductionSpec r) (a : Input) :
    (2 / 3 : ℝ≥0∞) ≤ (solveSet r a).value.toOuterMeasure {s | Complete a s} := by
  by_cases h : a.n < 2
  · simpa [solveSet,h,PMF.toOuterMeasure_pure_apply,small_complete a h] using
      (show (2 / 3 : ℝ≥0∞) ≤ 1 by rw [← Amplification.two_thirds_add_one_third]; exact le_self_add)
  · simpa only [solveSet,ite_eq_right h,value_mapC] using large_complete r hr a

private theorem solve_legal (r : Reduction) (a : Input) :
    ∀ s ∈ (solveSet r a).value.support, s.Nonempty ∧ ∀ w ∈ s, w ∈ lattice a.B ∧ w ≠ 0 := by
  intro s hs
  by_cases h : a.n < 2
  · simp only [solveSet,ite_eq_left h,Comp.value_pure,PMF.mem_support_pure_iff] at hs
    subst s
    obtain ⟨x,hx⟩ := exists_isShortestInfinity a.B a.valid.1 a.valid.2
    have hc := small_complete a h
    exact ⟨⟨x,(hc x).mpr hx⟩,fun w hw => ⟨((hc w).mp hw).1,((hc w).mp hw).2.1⟩⟩
  · simp only [solveSet,ite_eq_right h,value_mapC,PMF.mem_support_map_iff] at hs
    obtain ⟨u,_,rfl⟩ := hs
    exact ⟨u.1.nonempty,u.1.legal⟩

theorem ordered_correct (a : Input) (s : Finset (Vec a.n)) (legal : ∀ v ∈ s, v ∈ lattice a.B) :
    (ordered a s).Nodup ∧ ∀ v, v ∈ ordered a s ↔ v ∈ s := by
  let keys := s.image (fun v => toLex (coord a.B v))
  have undo (v : Vec a.n) (hv : v ∈ s) : latticeMap a.B (coord a.B v) = v := by
    obtain ⟨z,rfl⟩ := (mem_lattice_iff _ _).mp (legal v hv)
    have key : coord a.B (latticeMap a.B z) = z := by
      ext i
      unfold coord
      rw [Implementation.rationalCoordinates_latticeMap _ a.valid.2]
      exact Rat.num_intCast _
    rw [key]
  refine ⟨(keys.sort_nodup (· ≤ ·)).map (fun _ _ h => ofLex.injective ((latticeMap_injective a.valid.2) h)),?_⟩
  intro v
  simp only [ordered,List.mem_map,Finset.mem_sort,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    simpa only [ofLex_toLex,undo x hx] using hx
  · intro hv
    exact ⟨_,⟨v,hv,rfl⟩,undo v hv⟩

/-- The five joins below pass each represented return to the next instruction
fragment. The old bank/arena is framed twice before the first search call. -/
def experiment (p : Prices) (r : Reduction) (a : Input) : Comp (Option (List (Vec a.n))) :=
  (mapC (fun _ => ()) (Model.parse a.n (encodeBasis a.B))).bind fun _ =>
  (mapC (fun _ => ()) (configure a.B a.valid.1)).bind fun _ =>
  (costed (overhead a.n a.S) ()).bind fun _ =>
  (budgeted (p.dispatchFee a) (solveSet r a).value).bind fun s =>
  (costed ((p.slots a+1)*p.callback.atInput a) (ordered a s)).bind fun vs =>
    costed (25*min (encodeVectorList vs).length (p.outputRoom a)+88) (some vs)

private def pipeline (O : Obligations) (a : Input) :
    let s := O.image
    Component s.source
      ⟨Unit,Option (List (Vec a.n)),fun _ => (raw a ∗ virgin s.prices a) ∗ auxiliary s.prices a,
        publishedList s.prices a,decodeAllOutput a.n,fun _ => experiment s.prices s.base.image.reduction a⟩
      (s.prices.window a) s.limit := by
  let s := O.image
  let p := s.prices
  let w := rootWindow a
  let L := s.limit
  obtain ⟨pa,pr,se,_⟩ := root_callables s.base.image.reduction a
  have bounds := Image.windowBounds p a
  let old (i : Image.Kernel) (q : Main.Request a i.id) (h : s.base.image.available s.base.image.reduction q w) :=
    s.library i a w q h (L := L) le_rfl bounds.1 bounds.2
  let first := old .parse .parse ⟨pa,by intro e; cases e⟩
  let params := old .parameters .parameters ⟨pr,by intro e; cases e⟩
  let seed := old .seed .seed ⟨se,by intro e; cases e⟩
  let buffers {t : Text} {q : Protocol} (c : Component t q (p.window a) L) (x : q.In) :=
    (c.framedInput x (virgin p a)).framedInput () (auxiliary p a)
  let dispatch := (O.dispatchRow.component a w .dispatch ⟨le_rfl,le_rfl,rfl⟩ L le_rfl).framedInput () (auxiliary p a)
  let dedup := (O.radixDedup O.resources).row.component a w .dedup ⟨le_rfl,le_rfl,rfl⟩ L le_rfl
  let write := (O.writeAll O.resources).component a w .write ⟨le_rfl,le_rfl,rfl⟩ L le_rfl
  exact (buffers first ()).thenCall ((buffers params ()).thenCall ((buffers seed ()).thenCall
    (dispatch.thenCall (dedup.thenCall write))))

/-- Includes prefixes ending inside a nested search or either radix buffer. -/
theorem program_prefix (O : Obligations) (a : Input) (fuel : ℕ) :
    let s := init (loadBits (encodeBasis a.B))
    let e := (O.image.prices.window a).env O.image.limit
    LinkedBounds.PrefixBounds (program O) s fuel e.cells e.width ∧
      WordRAM.Compiler.SourceBounds (program O) (WordRAM.Source.normalize (program O) s) fuel e.cells e.width := by
  let top := pipeline O a
  let input := initialFrame O.image.prices a
  have hf := standalone_prefix (top.refines.prefix ()) (init (loadBits (encodeBasis a.B))) input
    (top.refines.valid () _ (holds_left input)) rfl rfl (Nat.le_max_left ..) fuel
  exact ⟨hf,sourceBounds_of_dense hf (fun i hi =>
    (initial_dense a i hi).trans_le (Image.windowBounds O.image.prices a).1)⟩

theorem experiment_value (p : Prices) (r : Reduction) (a : Input) :
    (experiment p r a).value = (solveSet r a).value.map (fun s => some (ordered a s)) := by
  simp only [experiment,Model.parse,configure,mapC,costed,Comp.value_bind,Comp.value_pay,
    Comp.value_pure,PMF.pure_bind,budgeted_value,PMF.map,Function.comp_def]

private def opsBound (p : Prices) (a : Input) :=
  let h := overhead a.n a.S
  h + (h + (h + (p.dispatchFee a + ((p.slots a+1)*p.callback.atInput a + (25*p.outputRoom a+88)))))

private theorem experiment_ops (p : Prices) (r : Reduction) (a : Input) :
    (experiment p r a).OpsLe (opsBound p a) := by
  apply Comp.opsLe_bind (PhaseCosts.map_ops _ (Comp.opsLe_pay_pure _ _))
  intro _ _
  apply Comp.opsLe_bind (PhaseCosts.map_ops _ (Comp.opsLe_pay_pure _ _))
  intro _ _
  apply Comp.opsLe_bind (Comp.opsLe_pay_pure _ _)
  intro _ _
  apply Comp.opsLe_bind (budgeted_ops _ _)
  intro _ _
  apply Comp.opsLe_bind (Comp.opsLe_pay_pure _ _)
  intro vs _
  exact PhaseCosts.ops_mono (Comp.opsLe_pay_pure _ _) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 25 (Nat.min_le_right (encodeVectorList vs).length (p.outputRoom a))) 88)

private abbrev PolyOn := Poly Input.X
private abbrev ExpOn := Exp Input.n Input.X

private theorem rate_poly (p : Polynomial) : PolyOn p.atInput :=
  (Poly.constant (p.coefficient+1)).mul (Poly.argument.pow p.degree)

private theorem slots_exp (p : Prices) : ExpOn p.slots :=
  (Exp.ofPoly (Poly.constant 2)).add Input.positive (Exp.exponential.mulPoly (rate_poly p.slotPoly))

private theorem output_exp (p : Prices) : ExpOn p.outputRoom :=
  ((slots_exp p).add Input.positive (Exp.ofPoly (Poly.constant 1))).mulPoly
    (((PhaseCosts.dim_poly.add Input.positive (Poly.constant 2)).mul
      (((Poly.constant 2).mul (rate_poly p.coordinate)).add Input.positive (Poly.constant 64))).mul
        (Poly.constant 16))

private theorem window_exp (p : Prices) : ExpOn (fun a => (p.window a).hi) := by
  let c (k : ℕ) := Exp.ofPoly (n := Input.n) (Poly.constant (X := Input.X) k)
  let add {f g : Input → ℕ} (hf : ExpOn f) (hg : ExpOn g) := hf.add Input.positive hg
  have start := add cap_growth (output_exp p)
  have aBuf := add (add start (c 4)) ((slots_exp p).mulPoly ((Poly.constant 3).mul PhaseCosts.dim_poly))
  have two : ExpOn (fun a => 2*p.slots a) :=
    ((slots_exp p).mulPoly (Poly.constant 2)).mono (fun a => (Nat.mul_comm 2 (p.slots a)).le)
  have vs := add (add (add (add (add aBuf (c 64)) two) (c 64)) two) (c 12)
  exact add (add vs (c 2)) ((slots_exp p).mulPoly ((Poly.constant 2).mul PhaseCosts.dim_poly))

private theorem address_poly {f : Input → ℕ} (exp : ExpOn f) : PolyOn (fun a => addressBits (f a)) := by
  obtain ⟨C,k,bound⟩ := exp
  have major := ((Poly.constant (X := Input.X) (addressBits C+2)).add Input.positive
    ((Poly.constant 2).mul PhaseCosts.dim_poly)).add Input.positive ((Poly.constant k).mul Poly.argument)
  apply major.mono
  intro a
  have h : addressBits (f a) ≤ addressBits (C*3^a.n*a.X^k) := Nat.size_le_size (bound a)
  have prod := Implementation.addressBits_mul_le (C*3^a.n) (a.X^k)
  have sub := Implementation.addressBits_mul_le C (3^a.n)
  have pow3 := Implementation.addressBits_pow_le 3 a.n
  have powX := Implementation.addressBits_pow_le a.X k
  have arg := Nat.mul_le_mul_left k (Implementation.MatrixParsing.addressBits_le_value a.X)
  rw [show addressBits 3 = 2 by decide,Nat.mul_comm a.n 2] at pow3
  omega

private theorem unit_poly (p : Prices) (L : ℕ) : PolyOn (fun a => (p.window a).unit L) := by
  have aw : PolyOn (fun a => addressBits (max (p.window a).hi L)) :=
    ((address_poly (window_exp p)).maximum Input.positive (Poly.constant (addressBits L))).mono
      (fun a => by rcases le_total (p.window a).hi L with h|h <;> simp [h])
  have w : PolyOn (fun a => (p.window a).width) := (rootWidth_poly.add Input.positive
    (PhaseCosts.dim_poly.mul ((rate_poly p.coordinate).add Input.positive (Poly.constant 2)))).add Input.positive
      (Poly.constant 8)
  have ew := (w.add Input.positive aw).add Input.positive (Poly.constant 2)
  exact ((Poly.constant 1).add Input.positive ((Poly.constant 3).mul aw)).add Input.positive
    ((ew.add Input.positive (Poly.constant 1)).pow 2)

private theorem ops_exp (p : Prices) : ExpOn (fun a => opsBound p a) := by
  let add {f g : Input → ℕ} (hf : ExpOn f) (hg : ExpOn g) := hf.add Input.positive hg
  let c (k : ℕ) := Exp.ofPoly (n := Input.n) (Poly.constant (X := Input.X) k)
  let fee := rate_poly p.callback
  have round : ExpOn p.roundFee := add (Exp.exponential.mulPoly (rate_poly p.basic)) (Exp.ofPoly fee)
  have dispatch : ExpOn (fun a => p.dispatchFee a) := add
    ((round.mulPoly (PhaseCosts.dim_poly.add Input.positive (Poly.constant 2))).mono
      (fun a => (Nat.mul_comm _ (p.roundFee a)).le)) (Exp.ofPoly ((Poly.constant 3).mul fee))
  have radix := (add (slots_exp p) (c 1)).mulPoly fee
  have write : ExpOn (fun a => 25*p.outputRoom a+88) := add
    (((output_exp p).mulPoly (Poly.constant 25)).mono (fun a => (Nat.mul_comm 25 _).le)) (c 88)
  let old := Exp.ofPoly (n := Input.n) PhaseCosts.fee_poly
  exact add old (add old (add old (add dispatch (add radix write))))

private theorem ordered_legal (a : Input) (s : Finset (Vec a.n)) (ne : s.Nonempty)
    (legal : ∀ w ∈ s, w ∈ lattice a.B ∧ w ≠ 0) :
    (ordered a s).Nodup ∧ ordered a s ≠ [] ∧ ∀ w ∈ ordered a s, w ∈ lattice a.B ∧ w ≠ 0 := by
  have h := ordered_correct a s fun w hw => (legal w hw).1
  obtain ⟨w,hw⟩ := ne
  exact ⟨h.1,List.ne_nil_of_mem ((h.2 w).mpr hw),fun v hv => legal v ((h.2 v).mp hv)⟩

/-- Public execution law at every fuel covering the charged time. The same
Returning produces the decoded law and the time estimate for each support path. -/
private theorem public_run (O : Obligations) (a : Input) (fuel : ℕ)
    (enough : (O.image.prices.window a).unit O.image.limit*opsBound O.image.prices a+2 ≤ fuel) :
    let P := program O
    let T := (O.image.prices.window a).unit O.image.limit*opsBound O.image.prices a+1
    (∀ t ∈ (execute P (encodeBasis a.B) fuel).support, t.halted = true ∧ t.time ≤ T ∧ LegalAllOutput a.B t.mem) ∧
    decodedAllOutputLaw a.n P (encodeBasis a.B) fuel =
      (solveSet O.image.base.image.reduction a).value.map (fun s => some (ordered a s)) := by
  let p := O.image.prices
  let red := O.image.base.image.reduction
  let P := program O
  let s := init (loadBits (encodeBasis a.B))
  let top := pipeline O a
  let old := top.certificate.exec.bound s+1
  let T := (p.window a).unit O.image.limit*opsBound p a+1
  have spec := top.refines.run () s emp old (opsBound p a) (initialFrame p a) rfl rfl
    (Nat.le_max_left ..) le_rfl (experiment_ops p red a)
  have stop (t : State) (ht : t ∈ (run P old s).support) : t.halted = true ∧ t.time ≤ s.time+T :=
    ⟨(spec.2.2.2 t ht).1,(spec.2.2.2 t ht).2.2.1⟩
  have margin : T+1 ≤ fuel := enough
  have actual : execute P (encodeBasis a.B) fuel = run P old s := by
    have e := run_timeCap_eq P s old (fuel-1) (fun t ht => ⟨(stop t ht).1,
      (stop t ht).2.trans (Nat.add_le_add_left (show T ≤ fuel-1 by omega) _)⟩)
    rwa [show fuel-1+1 = fuel by omega] at e
  have law : (execute P (encodeBasis a.B) fuel).map (fun t => decodeAllOutput a.n t.mem) =
      (solveSet red a).value.map (fun s => some (ordered a s)) := by
    rw [actual]
    exact spec.1.trans (experiment_value p red a)
  have stopped (t) (ht : t ∈ (execute P (encodeBasis a.B) fuel).support) := stop t (actual ▸ ht)
  constructor
  · intro t ht
    have hh := stopped t ht
    have read : decodeAllOutput a.n t.mem ∈ ((solveSet red a).value.map (fun s => some (ordered a s))).support := by
      rw [← law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨t,ht,rfl⟩
    obtain ⟨out,ho,eqn⟩ := (PMF.mem_support_map_iff ..).mp read
    obtain ⟨ne,legal⟩ := solve_legal red a out ho
    exact ⟨hh.1,by simpa only [s,init,FasterSVP.RAM.init,Nat.zero_add] using hh.2,
      ordered a out,eqn.symm,ordered_legal a out ne legal⟩
  · apply Eq.trans _ law
    apply bind_congr_support
    intro t ht
    simp [observedAllOutput,(stopped t ht).1]

/-- A uniform bound, including sparse peak, and the full ordered-list law
from the original tagged input on the enumeration program. -/
theorem program_law (O : Obligations) :
    ∃ C k : ℕ, 1 ≤ C ∧ ∀ a : Input,
      let bound := exponentialPolyBound C k a.n a.S
      EveryExecution (program O) (encodeBasis a.B) bound bound bound (LegalAllOutput a.B) ∧
      decodedAllOutputLaw a.n (program O) (encodeBasis a.B) bound =
        (solveSet O.image.base.image.reduction a).value.map (fun s => some (ordered a s)) := by
  let p := O.image.prices
  let U (a : Input) := (p.window a).unit O.image.limit
  have paid : ExpOn (fun a => opsBound p a * U a + 2) :=
    ((ops_exp p).mulPoly (unit_poly p _)).add Input.positive (Exp.ofPoly (Poly.constant 2))
  obtain ⟨C,k,h⟩ := paid
  refine ⟨2*C+3,k+2,by omega,fun a => ?_⟩
  let b := exponentialPolyBound C k a.n a.S
  let fuel := exponentialPolyBound (2*C+3) (k+2) a.n a.S
  have time : U a * opsBound p a + 2 ≤ b := by
    rw [Nat.mul_comm (U a)]
    exact h a
  have spaceBound : space (loadBits (encodeBasis a.B)) + 2*b ≤ fuel :=
    (Nat.add_le_add_right (space_loadBits_le _) _).trans (exponentialPolyBound_absorbs_space C k a.n a.S)
  obtain ⟨run,law⟩ := public_run O a fuel (time.trans (by omega))
  refine ⟨?_,law⟩
  intro t ht
  obtain ⟨halt,htime,legal⟩ := run t ht
  have tb : t.time ≤ b := htime.trans ((Nat.le_succ _).trans time)
  have peak := peak_le_input_plus_twice_time (program O) fuel (loadBits (encodeBasis a.B)) t ht
  exact ⟨halt,tb.trans (by omega),peak.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 tb) _).trans spaceBound),legal⟩

theorem main_of_obligations (O : Obligations) : AllShortestSpec (program O) := by
  obtain ⟨C,k,hC,pub⟩ := program_law O
  refine ⟨C,k,hC,fun n B hB => ?_⟩
  let a : Input := ⟨n,B,hB⟩
  obtain ⟨run,law⟩ := pub a
  refine ⟨run,?_⟩
  rw [allSuccessProb,law,PMF.toOuterMeasure_map_apply]
  let r := O.image.base.image.reduction
  apply (solve_complete r O.image.base.reductionGeometry a).trans
  apply PMF.toOuterMeasure_mono
  intro s hs
  obtain ⟨ne,legal⟩ := solve_legal r a s hs.2
  have out := ordered_legal a s ne legal
  have members := (ordered_correct a s fun w hw => (legal w hw).1).2
  exact ⟨ordered a s,rfl,out.1,out.2.1,fun w => (members w).trans (hs.1 w)⟩

end LinftySVP.Layered.Enumeration
