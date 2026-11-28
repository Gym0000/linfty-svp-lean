import LinftySVP.Layered.Proofs.LossGeometry
import LinftySVP.Moments.Target

/-! Extract a compatible shortest difference from two private ideal trees
at the same root, using the occurrence moments of the frozen law. -/

noncomputable section
namespace LinftySVP.Layered.Main.ExtractionMoments

open Algorithm Model LossProbability LossGeometry
open Moments
open scoped Classical ENNReal BigOperators

private theorem finite_pure {α : Type*} (a : α) : (PMF.pure a).support.Finite :=
  (FiniteLaw.pure a).finite_support

private theorem finite_map {α β : Type*} {p : PMF α} (h : p.support.Finite) (f : α → β) :
    (p.map f).support.Finite := (FiniteLaw.map ⟨p, h⟩ f).finite_support

private theorem finite_bind {α β : Type*} {p : PMF α} (h : p.support.Finite)
    {f : α → PMF β} (hf : ∀ a, (f a).support.Finite) : (p.bind f).support.Finite :=
  ((FiniteLaw.mk p h).bind (fun a => ⟨f a, hf a⟩)).finite_support

private theorem finite_foldl {α ι : Type*} (step : PMF α → ι → PMF α)
    (hstep : ∀ p i, p.support.Finite → (step p i).support.Finite)
    (ids : List ι) (p : PMF α) (hp : p.support.Finite) :
    (ids.foldl step p).support.Finite := by
  induction ids generalizing p with
  | nil => exact hp
  | cons i ids ih => exact ih _ (hstep p i hp)

private theorem finite_idealIndex (m : ℕ) : (idealIndex m).support.Finite := by
  cases m with
  | zero => exact finite_pure 0
  | succ m => exact finite_map (Set.toFinite _) Fin.val

private theorem finite_idealLeaf {n : ℕ} (d : GridData n) (c : Vec n) :
    (Model.idealLeaf d c).support.Finite := by
  unfold Model.idealLeaf
  dsimp only
  generalize idealCoin (proposals d / (⌈proposals d⌉₊ : ℕ)) = coin
  generalize ⌈proposals d⌉₊ = m
  induction m with
  | zero => exact finite_pure []
  | succ m ih =>
    apply finite_bind ih
    intro xs
    apply finite_map
    apply finite_bind (finite_idealIndex _)
    intro a
    split
    · exact finite_map (Set.toFinite _) _
    · exact finite_pure none

private theorem finite_idealMerge {n : ℕ} (d : GridData n) (j : ℕ) (xs ys : List (Vec n)) :
    (idealMerge d j xs ys).support.Finite := by
  unfold idealMerge
  dsimp only
  refine finite_foldl _ ?_ _ _ (finite_pure [])
  intro p ij hp
  split
  · exact finite_bind hp (fun _ => finite_map (Set.toFinite _) _)
  · exact hp

private theorem finite_idealBuild {n : ℕ} (d : GridData n) (k : ℕ) (c : Vec n) :
    (idealBuild d k c).support.Finite := by
  induction k generalizing c with
  | zero => exact finite_idealLeaf d c
  | succ k ih =>
    unfold idealBuild
    apply finite_bind (finite_map (finite_idealIndex _) _)
    intro a
    exact finite_bind (ih a) (fun xs => finite_bind (ih _) (finite_idealMerge d _ xs))

def law {n : ℕ} (d : GridData n) (k : ℕ) (z : Vec n) : FiniteLaw (List (Vec n)) :=
  ⟨idealBuild d k z, finite_idealBuild d k z⟩

private theorem count_ofFn {α : Type*} [BEq α] [LawfulBEq α] (k : ℕ) (f : Fin k → α) (x : α) :
    (List.ofFn f).count x = ∑ i, if f i = x then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp only [beq_iff_eq]
    exact Nat.add_comm _ _

private theorem count_ofList {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) (x : α) :
    (OccurrenceList.ofList xs).count x = xs.count x := by
  have h := count_ofFn (OccurrenceList.ofList xs).length (OccurrenceList.ofList xs).value x
  rw [← OccurrenceList.count_eq_sum] at h
  change (OccurrenceList.ofList xs).toList.count x = (OccurrenceList.ofList xs).count x at h
  rw [OccurrenceList.toList_ofList] at h
  exact h.symm

private theorem pairCount_ofList {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (xs : List α) (x y : α) :
    (OccurrenceList.ofList xs).pairCount x y =
      xs.count x * (xs.count y - if x = y then 1 else 0) := by
  rw [OccurrenceList.pairCount_eq_nat_sub, count_ofList, count_ofList]
  by_cases h : x = y
  · simp only [h, ite_true, Nat.mul_sub_left_distrib, mul_one]
  · simp only [h, ite_false, Nat.sub_zero]

private theorem ofReal_expect_nat {α : Type*} (p : FiniteLaw α) (f : α → ℕ) :
    ENNReal.ofReal (p.expect fun a => (f a : ℝ)) =
      ∑' a, p.pmf a * (f a : ℝ≥0∞) := by
  rw [FiniteLaw.expect, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  rw [tsum_eq_sum (s := p.support)]
  · apply Finset.sum_congr rfl
    intro a _
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.pmf.apply_ne_top a),
      ENNReal.ofReal_natCast]
  · intro a ha
    simp only [p.pmf_eq_zero_of_not_mem ha, zero_mul]

private def allowed {n : ℕ} (d : GridData n) (k : ℕ) (z : Vec n) : Finset (Vec n) :=
  (Merge.childSet d.gamma.basis d.delta (radiusAt d k) (quotientOf d z)).image Subtype.val

private theorem allowed_iff {n : ℕ} {d : GridData n} {k : ℕ} {z x : Vec n}
    (hd : Admissible d) (hz : z ∈ Grid.grid n d.delta) :
    x ∈ allowed d k z ↔ x ∈ cube (radiusAt d k) ∧ x-z ∈ lattice d.gamma.basis := by
  rw [allowed, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hc, hc'⟩ := (Merge.mem_childSet _ hd.2.1 _ x).mp hx
    rw [quotientOf, dite_eq_left hz, Grid.classOf_eq_iff] at hc'
    exact ⟨hc, hc'⟩
  · rintro ⟨hc, hl⟩
    have hx := (Grid.grid n d.delta).add_mem (hd.2.2.2.1 hl) hz
    rw [sub_add_cancel] at hx
    refine ⟨⟨x, hx⟩, (Merge.mem_childSet _ hd.2.1 _ _).mpr ⟨hc, ?_⟩, rfl⟩
    rw [quotientOf, dite_eq_left hz, Grid.classOf_eq_iff]
    exact hl

private def intensity {n : ℕ} (d : GridData n) (k : ℕ) : ℝ :=
  (N n : ℝ) * covolume d.gamma.basis / (2*(radiusAt d k : ℝ))^n

private theorem intensity_pos {n : ℕ} {d : GridData n} (hd : Admissible d) (k : ℕ) :
    0 < intensity d k := by
  have hr : 0 < (radiusAt d k : ℝ) := by
    rw [radiusAt, rationalWidth_eq]
    exact width_pos _ _ (by exact_mod_cast hd.1)
  exact div_pos (mul_pos (by exact_mod_cast N_pos n) (covolume_pos hd.2.2.1)) (by positivity)

private theorem ideal_momentBounds {n : ℕ} (d : GridData n) (hd : Admissible d)
    {k : ℕ} {z : Vec n} (hz : z ∈ Grid.grid n d.delta) (hm : MomentsAt d k z) {K : ℝ}
    (hK₁ : 1 ≤ K) (hK : factorAt d k ≤ K) :
    MomentBounds ((law d k z).map OccurrenceList.ofList) (allowed d k z) (intensity d k) K := by
  let P := law d k z
  let A := intensity d k
  let L := P.map OccurrenceList.ofList
  have hA := (intensity_pos hd k).le
  obtain ⟨hs, hmean, hsecond⟩ := hm
  refine ⟨?_, hA, hK₁, ?_, ?_⟩
  · intro l hl i
    obtain ⟨xs, hxs, rfl⟩ := (PMF.mem_support_map_iff ..).mp ((FiniteLaw.mem_support L l).mp hl)
    exact (allowed_iff hd hz).mpr (hs xs hxs _ (List.get_mem _ _))
  · intro x hx
    have h := hmean x ((allowed_iff hd hz).mp hx)
    have he : firstMoment L x = P.expect (fun xs => (xs.count x : ℝ)) := by
      rw [firstMoment, FiniteLaw.expect_map]
      simp only [Function.comp_def, count_ofList]
    change (∑' xs, P.pmf xs * (xs.count x : ℝ≥0∞)) = ENNReal.ofReal A at h
    rw [← ofReal_expect_nat P (fun xs => xs.count x), ← he] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (firstMoment_nonneg _ _), ENNReal.toReal_ofReal hA] at h'
  · intro x hx y hy
    have h := hsecond x y ((allowed_iff hd hz).mp hx) ((allowed_iff hd hz).mp hy)
    let f := fun (xs : List (Vec n)) => xs.count x * (xs.count y - if x = y then 1 else 0)
    have he : factorialMoment L x y = P.expect (fun xs => (f xs : ℝ)) := by
      rw [factorialMoment, FiniteLaw.expect_map]
      simp only [Function.comp_def, pairCount_ofList, f]
    change (∑' xs, P.pmf xs * (xs.count x : ℝ≥0∞) *
      ((xs.count y - if x = y then 1 else 0 : ℕ) : ℝ≥0∞)) ≤ _ at h
    simp_rw [mul_assoc, ← Nat.cast_mul] at h
    change (∑' xs, P.pmf xs * (f xs : ℝ≥0∞)) ≤ ENNReal.ofReal (factorAt d k)*ENNReal.ofReal A^2 at h
    have hf : ENNReal.ofReal (factorAt d k) * ENNReal.ofReal A^2 ≤ ENNReal.ofReal (K * A^2) := by
      rw [← ENNReal.ofReal_pow hA, ← ENNReal.ofReal_mul' (sq_nonneg A)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK (sq_nonneg A))
    have hh := h.trans hf
    rw [← ofReal_expect_nat P f, ← he] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (sq_nonneg A))).mp hh

private theorem factorAt_one_le {n : ℕ} (d : GridData n) (k : ℕ) : 1 ≤ factorAt d k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [factorAt]
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ ih)
    linarith [Analysis.theta_nonneg d.gamma.basis (radiusAt d k),
      show 0 ≤ (2 : ℝ)^(n+1)/(N n : ℝ) by positivity]

theorem factorAt_bound {n : ℕ} (d : GridData n)
    (hθ : ∀ j < treeDepth n, Analysis.theta d.gamma.basis (radiusAt d j) ≤ 1/(2 : ℝ)^h n) :
    factorAt d (treeDepth n) ≤ Real.exp (epsilonBudget n) := by
  let s : ℝ := 1/(2 : ℝ)^h n + (2 : ℝ)^(n+1)/(N n : ℝ)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have aux (k : ℕ) (hk : k ≤ treeDepth n) : factorAt d k ≤ Real.exp (((2 : ℝ)^k-1)*s) := by
    induction k with
    | zero => simp [factorAt]
    | succ k ih =>
      have hk' : k < treeDepth n := by omega
      have hone : 1 + Analysis.theta d.gamma.basis (radiusAt d k) + (2 : ℝ)^(n+1)/(N n : ℝ) ≤ Real.exp s := by
        have hh : 1 + Analysis.theta d.gamma.basis (radiusAt d k) + (2 : ℝ)^(n+1)/(N n : ℝ) ≤ 1+s := by
          dsimp [s]
          linarith [hθ k hk']
        exact hh.trans (by simpa only [add_comm] using Real.add_one_le_exp s)
      rw [factorAt]
      calc
        _ ≤ (Real.exp (((2 : ℝ)^k-1)*s))^2 * Real.exp s :=
          mul_le_mul (pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1).trans (factorAt_one_le d k))
            (ih hk'.le) 2) hone
            (by linarith [Analysis.theta_nonneg d.gamma.basis (radiusAt d k),
              show 0 ≤ (2 : ℝ)^(n+1)/(N n : ℝ) by positivity]) (by positivity)
        _ = _ := by
          rw [pow_two, ← Real.exp_add, ← Real.exp_add, pow_succ]
          congr 1
          ring
  refine (aux _ le_rfl).trans (Real.exp_le_exp.mpr ?_)
  have hQ : (2 : ℝ)^treeDepth n ≤ Q n := by
    rw [treeDepth_eq, Q, Nat.cast_pow]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ)^treeDepth n - 1 ≤ Q n) hs

private theorem success_constant (n : ℕ) (hn : 1 ≤ n) :
    (17/18 : ℝ) ≤ targetSuccessLower n := by
  have hb : (3 : ℝ) ≤ (n : ℝ) + 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hε : epsilonBudget n ≤ 1/1000 := (epsilonBudget_simple_bound n).trans <|
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hb 10)).trans (by norm_num)
  have hP := (SuperlatticeLoss.parameter_pow_ge n).2
  have hM : (10000 : ℝ) ≤ targetMassLower n := by
    unfold targetMassLower
    rw [show (2 : ℝ)^(2*h n) = ((2 : ℝ)^h n)^2 by rw [mul_comm, pow_mul]]
    apply (le_div_iff₀ (by positivity [eta_nonneg n])).mpr
    have h₁ : (1 + eta n)^(2*n) ≤ 9 := eta_power_bound hn
    have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4096) hP 2
    linarith
  have hs : (100 : ℝ) ≤ Real.sqrt (targetMassLower n) := by
    have h := Real.sqrt_le_sqrt hM
    have hsq : Real.sqrt 10000 = (100 : ℝ) := by norm_num
    rwa [hsq] at h
  simp only [targetSuccessLower, one_div]
  have hpos : 0 ≤ (Real.sqrt (targetMassLower n))⁻¹ := by positivity
  apply (le_div_iff₀ (by positivity)).mpr
  have hden := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (Real.sqrt (targetMassLower n))⁻¹)
    (add_le_add_right (inv_anti₀ (by norm_num) hs) 1) 2
  calc
    _ ≤ (17/18 : ℝ) * (1 + (100 : ℝ)⁻¹)^2 := mul_le_mul_of_nonneg_left hden (by norm_num)
    _ ≤ 1 - 2 * epsilonBudget n := by linarith
    _ ≤ _ := by linarith only [Real.add_one_le_exp (-2 * epsilonBudget n)]

private theorem law_probability {α : Type*} (p : FiniteLaw α) (E : α → Prop) :
    (p.pmf.toOuterMeasure {a | E a}).toReal = Target.probability p E := by
  have he : p.pmf.toOuterMeasure {a | E a} =
      p.pmf.toOuterMeasure (p.support.filter E : Set α) := by
    apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
    ext a
    simp
    tauto
  rw [he, PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum, Target.probability_eq_sum]
  intro a _
  exact p.pmf.apply_ne_top a

def pairLaw {α : Type*} (P : PMF α) : PMF (α × α) :=
  P.bind fun xs => P.map (Prod.mk xs)

theorem ideal_missed_le (a : Input) (d : GridData a.n) (hd : Admissible d)
    (z : Vec a.n) (hz : z ∈ Grid.grid a.n d.delta) (he : d.ell = chosenScale a.B a.valid)
    (hsub : latticeSubgroup a.B ≤ latticeSubgroup d.gamma.basis)
    (hθ : ∀ j < treeDepth a.n, Analysis.theta d.gamma.basis (radiusAt d j) ≤ 1/(2 : ℝ)^h a.n)
    (hD : (d.ell : ℝ)^a.n / (4*(9/8 : ℝ)^a.n*2^(4*h a.n)) ≤ covolume d.gamma.basis)
    (ht : TreeMoments) (hj : ¬fewMidpoints d z (target a.B a.valid)) :
    (pairLaw (idealBuild d (treeDepth a.n) z)).toOuterMeasure
      {ls | missedPair d.ell (target a.B a.valid) ls.1 ls.2} ≤ 1/18 := by
  let k := treeDepth a.n
  let B := d.gamma.basis
  let v := target a.B a.valid
  have hv := (exists_isShortestInfinity a.B a.valid.1 a.valid.2).choose_spec
  let v' : Grid.grid a.n d.delta := ⟨v, hd.2.2.2.1 (hsub hv.1)⟩
  let c := quotientOf d z
  let S := Geometry.targetPairs B d.delta d.ell v' c
  let left := fun p : Grid.grid a.n d.delta × Grid.grid a.n d.delta => p.1.val
  let right := fun p : Grid.grid a.n d.delta × Grid.grid a.n d.delta => p.2.val
  let A := intensity d k
  let P := law d k z
  let L := P.map OccurrenceList.ofList
  have hscale := (chosenScale_spec a.B a.valid).2.2
  rw [← he] at hscale
  have hshape (p) (hp : p ∈ S) := Geometry.shortest_targetPairs_supported hd.2.1 hd.1 B v' hv hscale c hp
  have hcoset (p) (hp : p ∈ S) := Geometry.targetPairs_coset B d.delta d.ell v' (hsub hv.1) c hp
  have hR : radiusAt d k = rationalWidth a.n d.ell 0 := by rw [radiusAt, Nat.sub_self]
  have hc : c = Grid.classOf B d.delta ⟨z,hz⟩ := by
    unfold c quotientOf
    exact dite_eq_left hz
  have hleft : ∀ p ∈ S, left p ∈ allowed d k z := by
    intro p hp
    apply (allowed_iff hd hz).mpr
    refine ⟨hR.symm ▸ (hshape p hp).1, ?_⟩
    have h := (hcoset p hp).1
    rw [hc, Grid.classOf_eq_iff] at h
    exact h
  have hright : ∀ p ∈ S, right p ∈ allowed d k z := by
    intro p hp
    apply (allowed_iff hd hz).mpr
    refine ⟨hR.symm ▸ (hshape p hp).2.1, ?_⟩
    have h := (hcoset p hp).2
    rw [hc, Grid.classOf_eq_iff] at h
    exact h
  have hrel : Target.OneToOne S left right :=
    ⟨fun x hx y hy h => Geometry.targetPairs_fst_injective _ _ _ _ _ hx hy (Subtype.ext h),
     fun x hx y hy h => Geometry.targetPairs_snd_injective _ _ _ _ _ hx hy (Subtype.ext h)⟩
  have hJ : (d.ell : ℝ)^a.n / (4*covolume B) ≤ (S.card : ℝ) := by
    rw [Geometry.targetPairs_card]
    exact le_of_not_gt ((not_congr (few_midpoints_iff d z v hz)).mp hj)
  have hJpos : 0 < S.card := by
    have h₀ : 0 < (d.ell : ℝ)^a.n / (4*covolume B) :=
      div_pos (pow_pos (by exact_mod_cast hd.1) _) (by positivity [covolume_pos hd.2.2.1])
    exact_mod_cast h₀.trans_le hJ
  have hA : 0 < A := intensity_pos hd k
  have hMass : targetMassLower a.n ≤ Target.mass A S.card := by
    have h₁ := targetMassLower_le_mass (by exact_mod_cast hd.1) hD
    refine le_trans h₁ (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hJ (sq_nonneg A)))
    unfold A intensity
    rw [hR, rationalWidth_eq]
    have hR₀ := (width_pos a.n 0 (show (0 : ℝ) < d.ell by exact_mod_cast hd.1)).ne'
    dsimp [B]
    field_simp [hR₀, (covolume_pos hd.2.2.1).ne'] <;> ring
  have hM := ideal_momentBounds d hd hz (ht a.n d a.valid.1 hd k le_rfl z hz)
    (Real.one_le_exp (epsilonBudget_nonneg a.n)) (factorAt_bound d hθ)
  have hb := Target.oneToOne_exponential_extraction hM hM S left right hrel hleft hright hA hJpos
  have hsuccess : (17/18 : ℝ) ≤ Target.probability (L.prod L)
      (fun ls => 0 < Target.relationMass S left right ls.1 ls.2) :=
    (success_constant a.n a.valid.1).trans <| by
      simpa only [targetSuccessLower, one_div] using
        (Target.extraction_bound_mono (ε := epsilonBudget a.n) (targetMassLower_pos a.n) hMass).trans hb
  have hhit (ls : OccurrenceList (Vec a.n) × OccurrenceList (Vec a.n))
      (hls : 0 < Target.relationMass S left right ls.1 ls.2) :
      ¬missedPair d.ell v ls.1.toList ls.2.toList := by
    obtain ⟨p, hp, i, j, hi, hj⟩ :=
      (Target.relationMass_pos_iff S left right ls.1 ls.2).mp hls
    intro hmiss
    apply hmiss
    refine ⟨ls.1.value i, List.mem_ofFn.mpr ⟨i,rfl⟩,
      ls.2.value j, List.mem_ofFn.mpr ⟨j,rfl⟩, ?_, ?_⟩
    · rw [hi, hj]
      exact congrArg Subtype.val (Geometry.targetPairs_difference B d.delta d.ell v' c hp)
    · rw [hi, hj]
      exact (hshape p hp).2.2
  apply measure_le_of_toReal_le _ _ (by norm_num)
  change ((P.prod P).pmf.toOuterMeasure {ls | missedPair d.ell v ls.1 ls.2}).toReal ≤ _
  rw [law_probability]
  have heq : Target.probability (L.prod L)
      (fun ls => missedPair d.ell v ls.1.toList ls.2.toList) =
      Target.probability (P.prod P) (fun ls => missedPair d.ell v ls.1 ls.2) := by
    simp only [Target.probability, FiniteLaw.expect_prod, L, FiniteLaw.expect_map,
      Function.comp_def, OccurrenceList.toList_ofList]
  rw [← heq]
  refine (Target.probability_mono _ (fun ls _ hmiss hp => hhit ls hp hmiss)).trans ?_
  rw [Target.probability_compl, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  linarith

end LinftySVP.Layered.Main.ExtractionMoments
