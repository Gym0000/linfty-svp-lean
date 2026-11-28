import LinftySVP.Layered.Proofs.SuperlatticeLoss
import LinftySVP.Layered.Proofs.CubeMinkowski

/-! The reduced basis and the root coset of the same chosen-scale experiment. -/

noncomputable section
namespace LinftySVP.Layered.Main.LossGeometry

open Algorithm Model LossProbability SuperlatticeLoss
open scoped Classical ENNReal

theorem reduced_sample (a : Input) (red : Reduction) (spec : ReductionSpec red)
    {ell : ℚ} (he : ell ∈ scaleGrid a.B a.valid.1) {p : ℕ} (prime : p.Prime)
    (hp : PrimeAt a ell p) {g g' : Gamma a.n}
    (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hred : Except.ok g' ∈ (preprocess red a.S ell g).value.support) :
    g'.p = p ∧ g'.basis.det ≠ 0 ∧
      ∃ u : GFH26a.V a.n p, u ≠ 0 ∧ u = (fun i => (g.u i : ZMod p)) ∧
        latticeSubgroup g'.basis = Superlattice.superlattice a.B p (Superlattice.sampleLift u) := by
  obtain ⟨hpEq, u, hu₀, hu, hlift⟩ := gamma_sample prime a.valid.1 hg
  obtain ⟨hd, hspan⟩ := gammaSpan_holds a ell he g ⟨p, hp, hg⟩ (hpEq ▸ prime)
  obtain ⟨A, hA, rfl, _⟩ := reduced_return hred
  have hv : ValidInput g.basis := ⟨a.valid.1, hd⟩
  simp only [reduced, ite_eq_left hv, costed_value, PMF.mem_support_pure_iff, Option.some.injEq] at hA
  have geo : Preprocessing.Geometry g.basis A := by
    rw [hA]
    simpa [Preprocessing.Geometry, Preprocessing.reductionFactor, reductionFactor] using spec _ hv
  refine ⟨hpEq, geo.det_ne_zero hd, u, hu₀, hu, ?_⟩
  rw [show latticeSubgroup A = latticeSubgroup g.basis from SetLike.ext' geo.1,
    hspan, hpEq, hlift]

theorem sampled_theta_le (L6 : Literature.BoxPeriodization) {n : ℕ} {B A : RationalBasis n}
    {p : ℕ} {g : Gamma n} {u : GFH26a.V n p} {ell R : ℚ} (hA : A.det ≠ 0)
    (hpEq : g.p = p) (hu : u = (fun i => (g.u i : ZMod p)))
    (hlat : latticeSubgroup A = Superlattice.superlattice B p (Superlattice.sampleLift u))
    (hell : 0 < ell) (hgood : ¬badGamma B ell g) (hR : R ∈ ell :: widths n ell) :
    Analysis.theta A R ≤ 1 / (2 : ℝ)^h n := by
  have hp : 0 < (R : ℝ) := (show 0 < (ell : ℝ) by exact_mod_cast hell).trans_le
    (width_mem_ge hell hR)
  rw [Geometry.sampled_basis_theta L6 B A hA p u hp hlat, hu, ← hpEq, one_div,
    ← zpow_natCast, ← zpow_neg]
  exact le_of_not_gt (fun hbad => hgood ⟨R, hR, hbad⟩)

theorem prime_at_upper (a : Input) {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p) :
    (p : ℝ) ≤ 4 * (primeTarget a.B (chosenScale a.B a.valid) : ℝ) := by
  let ell := chosenScale a.B a.valid
  let P := primeTarget a.B ell
  have he := chosenScale_spec a.B a.valid
  have hell := scaleGrid_positive a.B a.valid.1 a.valid.2 he.1
  have hP : (1 : ℚ) ≤ P := by
    have hw : (ell : ℝ)^a.n ≤ covolume a.B :=
      (pow_le_pow_left₀ (by exact_mod_cast hell.le) he.2.1 _).trans
        (Proofs.cubeMinkowski_holds.shortestLength_pow_le_covolume a.B a.valid.1 a.valid.2)
    rw [← Rat.cast_le (K := ℝ), Rat.cast_one]
    change 1 ≤ (primeTarget a.B ell : ℝ)
    rw [primeTarget_real]
    have hden : 0 < (ell : ℝ)^a.n := pow_pos (by exact_mod_cast hell) _
    have hvol : 1 ≤ covolume a.B / (ell : ℝ)^a.n := (one_le_div hden).2 hw
    have hpow : 1 ≤ (9/8 : ℝ)^a.n := one_le_pow₀ (by norm_num)
    have htail : 1 ≤ (2 : ℝ)^(4*h a.n) := one_le_pow₀ (by norm_num)
    calc
      1 ≤ ((9/8 : ℝ)^a.n * (covolume a.B / (ell : ℝ)^a.n)) * (2 : ℝ)^(4*h a.n) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpow hvol) htail
      _ = _ := by ring
  have hy : (primeSearchLower a.B ell : ℚ) ≤ 2 * P := by
    change (↑(max 2 ⌈P⌉₊) : ℚ) ≤ 2 * P
    rw [Nat.cast_max]
    apply max_le
    · push_cast
      linarith
    · have hc := Nat.ceil_lt_add_one (show 0 ≤ P by linarith)
      linarith
  have hpq : (p : ℚ) ≤ 2 * (primeSearchLower a.B ell : ℚ) := by
    exact_mod_cast (prime_at_range hp).2
  exact_mod_cast (show (p : ℚ) ≤ 4 * P by linarith)

theorem ell_grid {n : ℕ} {d : GridData n} (hd : Admissible d) : d.ell ∈ Grid.grid1 d.delta := by
  obtain ⟨k, hk⟩ := hd.2.2.2.2.2.1
  refine ⟨2*k, ?_⟩
  have hh := (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hd.2.1.ne')).mp hk
  push_cast
  linarith [show d.ell = (k : ℚ)*(2*d.delta) from hh]

def quotientOf {n : ℕ} (d : GridData n) (z : Vec n) :
    Grid.GridQuotient d.gamma.basis d.delta :=
  if hz : z ∈ Grid.grid n d.delta then Grid.classOf _ _ ⟨z, hz⟩ else 0

theorem midpoint_count {n : ℕ} (d : GridData n) (v z : Vec n)
    (hz : z ∈ Grid.grid n d.delta) :
    ((Geometry.targetPoints d.delta d.ell v).filter
      (fun x => x.val-z ∈ lattice d.gamma.basis)).card =
      Geometry.targetCount d.gamma.basis d.delta d.ell v (quotientOf d z) := by
  rw [quotientOf, dite_eq_left hz]
  unfold Geometry.targetCount Geometry.fiberCount
  congr 1
  apply Finset.filter_congr
  intro x _
  exact (Grid.classOf_eq_iff _ _ x ⟨z, hz⟩).symm

theorem few_midpoints_iff {n : ℕ} (d : GridData n) (z v : Vec n)
    (hz : z ∈ Grid.grid n d.delta) :
    fewMidpoints d z v ↔ (Geometry.targetCount d.gamma.basis d.delta d.ell v
      (quotientOf d z) : ℝ) < (d.ell : ℝ)^n / (4 * covolume d.gamma.basis) := by
  unfold fewMidpoints
  rw [midpoint_count d v z hz, ← Rat.cast_lt (K := ℝ)]
  simp only [Rat.cast_natCast, Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_abs, covolume]

private theorem idealShift_grid {n : ℕ} {d : GridData n} (hd : Admissible d)
    {z : Vec n} (hz : z ∈ (idealShift d).support) : z ∈ Grid.grid n d.delta := by
  unfold idealShift at hz
  obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact (Grid.grid n d.delta).sub_mem
    (fun i => ⟨(digit (period d) x i.val : ℤ), by simp⟩)
    (hd.2.2.2.1 ⟨_, rfl⟩)

theorem idealShift_quotient {n : ℕ} (huni : GridUniform) (d : GridData n) (hd : Admissible d) :
    (idealShift d).map (quotientOf d) =
      Geometry.gridShiftLaw d.gamma.basis hd.2.2.1 d.delta hd.2.1 hd.2.2.2.1 := by
  let F := Grid.GridQuotient d.gamma.basis d.delta
  let : Finite F := Grid.finite_gridQuotient _ hd.2.2.1 _ hd.2.1 hd.2.2.2.1
  let : Fintype F := Fintype.ofFinite F
  ext c
  obtain ⟨v, rfl⟩ := Grid.classOf_surjective d.gamma.basis d.delta c
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hsame : (idealShift d).toOuterMeasure
      (quotientOf d ⁻¹' {Grid.classOf d.gamma.basis d.delta v}) =
      (idealShift d).toOuterMeasure {z | z-v ∈ lattice d.gamma.basis} := by
    apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    apply and_congr_left
    intro hz
    simp only [quotientOf, dite_eq_left (idealShift_grid hd hz), Grid.classOf_eq_iff]
  rw [hsame, huni n d hd v v.property]
  change _ = Grid.uniformPMF F _
  rw [Grid.uniformPMF_apply, Nat.card_eq_fintype_card]

theorem idealShift_few_midpoints {n : ℕ} (huni : GridUniform) (d : GridData n) (hd : Admissible d)
    (v : Vec n) :
    (idealShift d).toOuterMeasure {z | fewMidpoints d z v} =
      (Geometry.gridShiftLaw d.gamma.basis hd.2.2.1 d.delta hd.2.1 hd.2.2.2.1).toOuterMeasure
        {c | (Geometry.targetCount d.gamma.basis d.delta d.ell v c : ℝ) <
          (d.ell : ℝ)^n / (4 * covolume d.gamma.basis)} := by
  rw [← idealShift_quotient huni d hd, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  apply and_congr_left
  intro hz
  exact few_midpoints_iff d z v (idealShift_grid hd hz)

theorem root_event_eq {n : ℕ} (B : RationalBasis n) (g : Gamma n) (ell : ℚ)
    (E : Set (GridData n × Vec n)) :
    let d : GridData n := ⟨g,ell,mesh B g.p ell⟩
    (root B g ell).value.toOuterMeasure (okEvent E) =
      (shift (inputSize B) d).value.toOuterMeasure (okEvent ((fun z => (d,z)) ⁻¹' E)) := by
  dsimp only
  rw [root, andThen, Comp.value_bind, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  apply tsum_congr
  rintro (e | z)
  · simp [PMF.toOuterMeasure_pure_apply]
  · simp [costed_value, PMF.toOuterMeasure_pure_apply, Set.indicator_apply]

theorem root_sample (a : Input) (red : Reduction) (spec : ReductionSpec red) (geom : GridGeometry red)
    {ell : ℚ} (he : ell ∈ scaleGrid a.B a.valid.1) {p : ℕ} (prime : p.Prime)
    (hp : PrimeAt a ell p) {g g' : Gamma a.n}
    (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (hr : Except.ok g' ∈ (preprocess red a.S ell g).value.support)
    {d : GridData a.n} {z : Vec a.n}
    (hroot : Except.ok (d,z) ∈ (root a.B g' ell).value.support) :
    d.ell = ell ∧ Admissible d ∧ z ∈ Grid.grid a.n d.delta ∧
      ∃ u : GFH26a.V a.n p, u ≠ 0 ∧ u = (fun i => (g.u i : ZMod p)) ∧
        latticeSubgroup d.gamma.basis = Superlattice.superlattice a.B p (Superlattice.sampleLift u) := by
  obtain ⟨hp', _, u, hune, hu, hlat⟩ := reduced_sample a red spec he prime hp hg hr
  have hdata := (root_return hroot).1
  have hgamma : d.gamma = g' := congrArg GridData.gamma hdata
  have hreached : RootAt red a ell d z := ⟨g', ⟨g, ⟨p,hp,hg⟩,hr⟩,hroot⟩
  have ⟨hd, hz⟩ := geom a ell he d z hreached (by (rw [hgamma,hp']; exact prime))
  exact ⟨congrArg GridData.ell hdata, hd, hz, u, hune, hu, by rw [hgamma]; exact hlat⟩

theorem root_event_le {n : ℕ} (B : RationalBasis n) (g : Gamma n) (ell : ℚ)
    (E : Set (GridData n × Vec n)) :
    let d : GridData n := ⟨g,ell,mesh B g.p ell⟩
    (root B g ell).value.toOuterMeasure (okEvent E) ≤
      (idealShift d).toOuterMeasure ((fun z => (d,z)) ⁻¹' E) := by
  dsimp only
  rw [root_event_eq]
  generalize (⟨g,ell,mesh B g.p ell⟩ : GridData n) = d
  exact shift_event_le d (inputSize B) ((fun z => (d,z)) ⁻¹' E)

private def rootContinuation {n : ℕ} {B : RationalBasis n} (best : Candidate B)
    (v : Visit n) : Answer (GridData n × Vec n) → Comp (Candidate B × Visit n)
  | .error e => stopVisit best v e
  | .ok (d,z) => trialAfterRoot best v d z

private theorem trialAfterReduction_eq {n : ℕ} {B : RationalBasis n} (best : Candidate B)
    (v : Visit n) (g' : Gamma n) (ell : ℚ) (he : v.ell = ell) :
    trialAfterReduction best v g' = (root B g' ell).bind (rootContinuation best v) := by
  rw [← he]
  rfl

theorem reduction_bind_le {n : ℕ} {B : RationalBasis n} (best : Candidate B) (v : Visit n)
    (g' : Gamma n) (ell : ℚ) (he : v.ell = ell) (E : Set (Candidate B × Visit n)) (ε : ℝ≥0∞)
    (onError : ∀ e, (stopVisit best v e).value.toOuterMeasure E ≤ ε)
    (onOk : ∀ d z, Except.ok (d,z) ∈ (root B g' ell).value.support →
      (trialAfterRoot best v d z).value.toOuterMeasure E ≤ ε) :
    (trialAfterReduction best v g').value.toOuterMeasure E ≤ ε := by
  rw [trialAfterReduction_eq best v g' ell he]
  exact answer_bind_le (fun e _ => onError e) (fun ⟨d,z⟩ h => onOk d z h)

theorem reduction_bind_bad_le {n : ℕ} {B : RationalBasis n} (best : Candidate B) (v : Visit n)
    (g' : Gamma n) (ell : ℚ) (he : v.ell = ell)
    (F : Set (Answer (GridData n × Vec n))) (E : Set (Candidate B × Visit n)) (ε : ℝ≥0∞)
    (hf : (root B g' ell).value.toOuterMeasure F ≤ ε)
    (onError : ∀ e, (stopVisit best v e).value.toOuterMeasure E ≤ 0)
    (onOk : ∀ d z, Except.ok (d,z) ∉ F →
      (trialAfterRoot best v d z).value.toOuterMeasure E ≤ 0) :
    (trialAfterReduction best v g').value.toOuterMeasure E ≤ ε := by
  rw [trialAfterReduction_eq best v g' ell he]
  have hs : ((root B g' ell).bind (rootContinuation best v)).value.toOuterMeasure E ≤ ε + 0 :=
    measure_le_add_of_comp_bind _ _ F E ε 0 hf fun
      | .error e, _, _ => onError e
      | .ok (d,z), _, h => onOk d z h
  exact hs.trans (add_zero _).le

end LinftySVP.Layered.Main.LossGeometry
