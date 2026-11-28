import LinftySVP.Layered.Proofs.WorkReservations

/-! Mean reservations for a reached internal merge and the shared-root
terminal search. The occurrence lists retain every repeated output. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Model LossProbability StopProbability ResourceProbability Moments LossGeometry
open scoped Classical ENNReal BigOperators

namespace WorkLoss

open private units units_pos mergeUnits merge_risk terminalUnits terminal_risk
  from LinftySVP.Layered.Proofs.WorkReservations
open private gridChildren gridChildren_projected gridChildren_moments projected ofList_projected
  representative diff_reduce_mem idealBuild_congr_coset radius_aligned radius_pos idealShift_grid
  class_representative reduce_class reduce_mem_grid gridPoint gridPoint_val
  from LinftySVP.Layered.Proofs.MergeMoments
open private canon shifted_canon from LinftySVP.Layered.Proofs.ResourceProbability
open private ofReal_expect_nat from LinftySVP.Layered.Proofs.ExtractionMoments

private def envelope (n : ℕ) := 32 * 3^n * 2^(6*h n)

private theorem canonical_child {n : ℕ} (d : GridData n) (hd : Admissible d) (k : ℕ)
    (hm : ∀ z ∈ Grid.grid n d.delta, MomentsAt d k z) (c : Coset d) :
    idealBuild d k (canon d c) = (gridChildren d k c).pmf.map projected := by
  rw [gridChildren_projected d k c hd.2.2.2.1 (hm _ (representative d c).property)]
  apply idealBuild_congr_coset d hd.2.2.1
  change reduceCoset d.gamma.basis (representative d c).val - (representative d c).val ∈
    latticeSubgroup d.gamma.basis
  rw [← neg_sub]
  exact (latticeSubgroup d.gamma.basis).neg_mem (diff_reduce_mem _ _)

private theorem child_means {n : ℕ} (d : GridData n) (hd : Admissible d) (k : ℕ)
    [Fintype (Coset d)] (hm : ∀ z ∈ Grid.grid n d.delta, MomentsAt d k z)
    (f : List (Vec n) → List (Vec n) → ℝ≥0∞) :
    mean (idealShift d) (fun c => mean (idealShift d) (fun z =>
      mean (idealBuild d k z) (fun xs =>
        mean (idealBuild d k (reduceCoset d.gamma.basis (z-c))) (f xs)))) =
      mean (Search.Internal.privateChildrenLaw (gridChildren d k) (gridChildren d k)).pmf
        (fun LR => f (projected LR.1) (projected LR.2)) := by
  rw [shift_uniform d hd, mean_map]
  simp_rw [mean_map]
  have hshift (c z : Coset d) :
      reduceCoset d.gamma.basis (canon d z-canon d c) = canon d (z-c) := by
    let s := gridPoint d.delta (canon d c)
    have hs : s.val = canon d c := gridPoint_val (reduce_mem_grid hd.2.2.2.1 (representative d c))
    rw [← hs, shifted_canon d hd z s, show Grid.classOf d.gamma.basis d.delta s = c from
      (reduce_class hd.2.2.2.1 (representative d c)).trans (class_representative d c)]
  simp_rw [hshift, canonical_child d hd k hm, mean_map]
  simp only [Search.Internal.privateChildrenLaw, FiniteLaw.bind]
  rw [← Tree.uniformLaw_prod_pmf (Coset d)]
  simp only [Tree.uniformLaw, FiniteLaw.prod, FiniteLaw.bind, FiniteLaw.map, FiniteLaw.ofFintype,
    mean_bind, mean_map]

private theorem radius_six {n : ℕ} (d : GridData n) (hd : Admissible d) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ 6 ∣ m ∧ radiusAt d k = m*d.delta := by
  obtain ⟨u,hu⟩ := hd.2.2.2.2.2.2.1 (treeDepth n-k) (Nat.sub_le ..)
  change radiusAt d k / (6*d.delta) = (u : ℚ) at hu
  have hp := radius_pos d hd k
  have hδ := hd.2.1
  have hu' : 0 < u := by exact_mod_cast (show (0 : ℚ) < u by rw [← hu]; positivity)
  have hc : (u.toNat : ℚ) = u := by exact_mod_cast Int.toNat_of_nonneg hu'.le
  refine ⟨6*u.toNat, by omega, dvd_mul_right _ _, ?_⟩
  rw [(div_eq_iff (by positivity : (6*d.delta) ≠ 0)).mp hu, Nat.cast_mul, hc]
  ring

private theorem ell_le_radius {n : ℕ} (d : GridData n) (hd : Admissible d) (k : ℕ) :
    d.ell ≤ radiusAt d k := by
  apply Rat.cast_le (K := ℝ).mp
  rw [radiusAt, rationalWidth_eq, width]
  exact le_mul_of_one_le_left (by exact_mod_cast hd.1.le) (widthRatio_at_least_one _ _)

private theorem dim_le_mesh_count {n : ℕ} (hn : 1 ≤ n) (d : GridData n) (hd : Admissible d)
    (k m : ℕ) (hm : radiusAt d k = m*d.delta) : n ≤ m := by
  have hr := ell_le_radius d hd k
  rw [hm] at hr
  have hδ := hd.2.1
  have hη := hd.2.2.2.2.2.2.2
  have hn10 : (n : ℚ) ≤ (n : ℚ)^10 := by
    simpa only [pow_one] using pow_right_mono₀ (by exact_mod_cast hn) (show 1 ≤ 10 by decide)
  have hsmall : d.delta*(n : ℚ)^10 ≤ d.ell := by
    rw [div_le_div_iff₀ hd.1 (by positivity)] at hη
    simpa using hη
  have hmul : (n : ℚ)*d.delta ≤ (m : ℚ)*d.delta := by
    calc
      _ ≤ (n : ℚ)^10*d.delta := mul_le_mul_of_nonneg_right hn10 hδ.le
      _ ≤ d.ell := by simpa only [mul_comm] using hsmall
      _ ≤ _ := hr
  exact_mod_cast le_of_mul_le_mul_right hmul hδ

private theorem N_square_bound (n : ℕ) :
    (N n : ℝ)^2 ≤ 4 * (2 : ℝ)^(6*h n) * (9/2 : ℝ)^n := by
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ N n) (N_upper n) 2
  refine hsq.trans_eq ?_
  have hp : ((2 : ℝ)^(3*h n))^2 = 2^(6*h n) := by
    rw [← pow_mul]
    congr 1
    omega
  have hr : (rootBase^n)^2 = (9/2 : ℝ)^n := by rw [← pow_mul, Nat.mul_comm n 2, pow_mul, rootBase_sq]
  calc
    _ = 4*((2 : ℝ)^(3*h n))^2*(rootBase^n)^2 := by ring
    _ = _ := by rw [hp,hr]

private theorem N_bound (n : ℕ) : (N n : ℝ) ≤ (2 : ℝ)^(3*h n)*(3 : ℝ)^n := by
  rw [N]
  exact_mod_cast Nat.mul_le_mul_left (2^(3*h n)) (k_le_three_pow n)

private theorem merge_mean_arith (n : ℕ) {e : ℝ} (he : 0 ≤ e) (he3 : e ≤ 3) :
    (3 : ℝ)^n + 2*(N n : ℝ) + 1 + (N n : ℝ)^2*(2/3 : ℝ)^n*e ≤ envelope n := by
  have hp : (2 : ℝ)^(3*h n) ≤ 2^(6*h n) := pow_right_mono₀ (by norm_num) (by omega)
  have hN := (N_bound n).trans (mul_le_mul_of_nonneg_right hp (by positivity))
  have h3 : 1 ≤ (3 : ℝ)^n := one_le_pow₀ (by norm_num)
  have hh : 1 ≤ (2 : ℝ)^(6*h n) := one_le_pow₀ (by norm_num)
  have hE : (3 : ℝ)^n ≤ 3^n * (2 : ℝ)^(6*h n) := le_mul_of_one_le_right (by positivity) hh
  have hs : (N n : ℝ)^2*(2/3 : ℝ)^n*e ≤ 12*3^n*(2 : ℝ)^(6*h n) := by
    calc
      _ ≤ (4*(2 : ℝ)^(6*h n)*(9/2 : ℝ)^n)*(2/3 : ℝ)^n*3 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (N_square_bound n) (by positivity)) he3 he (by positivity)
      _ = _ := by
        have heq : (9/2 : ℝ)^n*(2/3 : ℝ)^n = 3^n := by rw [← mul_pow]; norm_num
        linear_combination (4*2^(6*h n)*3) * heq
  simp only [envelope, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  linarith

private theorem mean_mul_right {α : Type} (p : PMF α) (f : α → ℝ≥0∞) (x : ℝ≥0∞) :
    mean p (fun a => f a*x) = mean p f*x := by
  unfold mean
  simp only [← mul_assoc]
  rw [ENNReal.tsum_mul_right]

private theorem merge_mean (a : Input) (d : GridData a.n) (hd : Admissible d) (tm : TreeMoments)
    (k : ℕ) (hk : k+1 ≤ treeDepth a.n) :
    mean (idealShift d) (fun c => mean (idealShift d) (fun z =>
      mean (idealBuild d k z) (fun xs =>
        mean (idealBuild d k (reduceCoset d.gamma.basis (z-c))) (fun ys =>
          (mergeUnits (rationalWidth a.n d.ell (treeDepth a.n-(k+1)+1)) xs ys : ℝ≥0∞) *
            (units a.n : ℝ≥0∞)⁻¹)))) ≤ (envelope a.n : ℝ≥0∞)*(units a.n : ℝ≥0∞)⁻¹ := by
  letI : Finite (Coset d) := Grid.finite_gridQuotient _ hd.2.2.1 _ hd.2.1 hd.2.2.2.1
  letI : Fintype (Coset d) := Fintype.ofFinite _
  let R := radiusAt d k
  have hR : rationalWidth a.n d.ell (treeDepth a.n-(k+1)+1) = R := by
    unfold R radiusAt
    congr 1
    omega
  have hm := tm a.n d a.valid.1 hd k (by omega)
  rw [hR, child_means d hd k hm, mean_mul_right]
  apply mul_le_mul_of_nonneg_right _ zero_le
  let C := gridChildren d k
  let P := Search.Internal.privateChildrenLaw C C
  obtain ⟨m,hmpos,hm6,hmR⟩ := radius_six d hd k
  have hi := fun c => Search.Internal.countIntensity_of_momentBounds (gridChildren_moments d hd k hm c)
  obtain ⟨hl,hr⟩ := Search.Internal.expect_grid_children_lengths d.gamma.basis hd.2.2.1 hd.2.1 hd.2.2.2.1
    m hmpos hmR (N a.n) C hi
  have hc := Search.Internal.expect_gridCandidateIds_length_le d.gamma.basis hd.2.2.1 hd.2.1 hd.2.2.2.1
    m hmpos hm6 hmR (N a.n) C hi
  have hdim := dim_le_mesh_count a.valid.1 d hd k m hmR
  have hexp : Real.exp ((a.n : ℝ)/m) ≤ 3 :=
    (Real.exp_le_exp.mpr ((div_le_one (by exact_mod_cast hmpos)).mpr (by exact_mod_cast hdim))).trans
      Real.exp_one_lt_three.le
  change mean P.pmf (fun LR => (mergeUnits R (projected LR.1) (projected LR.2) : ℝ≥0∞)) ≤ _
  rw [mean, ← ofReal_expect_nat]
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have hunits (LR : OccurrenceList (Grid.grid a.n d.delta) × OccurrenceList (Grid.grid a.n d.delta)) :
      (mergeUnits R (projected LR.1) (projected LR.2) : ℝ) =
        (3 : ℝ)^a.n + LR.1.length + LR.2.length + 1 +
          ((Search.InternalWork.gridCandidateIds R LR.1 LR.2).length : ℝ) := by
    unfold mergeUnits
    rw [ofList_projected LR.1, ofList_projected LR.2]
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, projected, List.length_map,
      OccurrenceList.toList, List.length_ofFn]
    rfl
  simp_rw [hunits]
  simp only [FiniteLaw.expect_add, FiniteLaw.expect_const, hl, hr]
  refine le_trans ?_ (merge_mean_arith a.n (Real.exp_pos _).le hexp)
  linarith

private theorem root_means {n : ℕ} (d : GridData n) (hd : Admissible d) (k : ℕ)
    [Fintype (Coset d)] (hm : ∀ z ∈ Grid.grid n d.delta, MomentsAt d k z)
    (f : Vec n → List (Vec n) → List (Vec n) → ℝ≥0∞) :
    mean (idealShift d) (fun z => mean (idealBuild d k z) (fun xs => mean (idealBuild d k z) (f z xs))) =
      mean (Search.rootedTerminalLaw d.gamma.basis d.delta (gridChildren d k) (gridChildren d k)).pmf
        (fun s => f (canon d s.1) (projected s.2.1) (projected s.2.2)) := by
  rw [shift_uniform d hd, mean_map]
  simp_rw [canonical_child d hd k hm, mean_map]
  simp only [Search.rootedTerminalLaw, FiniteLaw.bind, FiniteLaw.prod, FiniteLaw.map,
    FiniteLaw.ofFintype, mean_bind, mean_map]

private theorem terminal_sites {n : ℕ} {d : GridData n} (hd : Admissible d) (k : ℕ) (c : Coset d) :
    Merge.childSet d.gamma.basis d.delta (radiusAt d k) c =
      (Search.terminalSites d.delta (radiusAt d k)).filter (fun x => Grid.classOf _ _ x = c) := by
  ext x
  rw [Merge.mem_childSet _ hd.2.1,Finset.mem_filter,Search.mem_terminalSites]
  have hg : ∀ i, x.val i ∈ Grid.translatedGrid1 d.delta 0 := by
    intro i
    obtain ⟨a,ha⟩ := x.property i
    exact ⟨a,by simpa only [Grid.point,zero_add] using ha⟩
  simp only [Geometry.TerminalCorrelation.mem_outerBox,Geometry.TerminalCorrelation.outerPoints,
    Grid.mem_intervalPoints hd.2.1,Set.mem_Ico,cube,Set.mem_ofPred_eq, hg, true_and]

private theorem terminal_aligned {n : ℕ} {d : GridData n} (hd : Admissible d) (k : ℕ) :
    Geometry.TerminalCorrelation.Aligned d.delta (radiusAt d k) d.ell := by
  refine ⟨radius_aligned d hd k, ?_⟩
  obtain ⟨u,hu⟩ := hd.2.2.2.2.2.1
  have hell := hd.1
  have hδ := hd.2.1
  have h' : 0 ≤ u := by exact_mod_cast (show (0 : ℚ) ≤ u by rw [← hu]; positivity)
  refine ⟨u.toNat, ?_⟩
  rw [show (u.toNat : ℚ) = u by exact_mod_cast Int.toNat_of_nonneg h']
  exact (div_eq_iff hd.2.1.ne').mp (by rwa [div_div, show (2 : ℚ)*d.delta = 2*d.delta from rfl])

private theorem exact_label {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    (g : Gamma n) (hp : 0 < g.p) (j : Fin n) (hj : pivot g.u = some j)
    (z x : Vec n) (hx : x-z ∈ Superlattice.superlattice B g.p (fun i => (g.u i : ℤ))) :
    label B g z x =
      (Superlattice.rootScalarLabel B g.p (fun i => (g.u i : ℤ)) j z x).val := by
  have hi := congrFun (Superlattice.labelCoordinates_integral B hB hp.ne' _ hx).2 j
  unfold Superlattice.scaledLabelCoordinates at hi
  rw [Superlattice.labelInverse_eq, ← rationalInverse_eq] at hi
  have hi' : (g.p : ℚ) * (rationalInverse B).mulVec (x-z) j =
      (Superlattice.integerLabelCoordinates B g.p (x-z) j : ℚ) := hi
  rw [label, hj]
  dsimp only [Superlattice.rootScalarLabel, Superlattice.scalarLabel]
  rw [hi', Int.floor_intCast, Int.cast_natCast]

private theorem reports_eq {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    (d : GridData n) (hd : Admissible d) [Fact d.gamma.p.Prime]
    (hΓ : latticeSubgroup d.gamma.basis = Superlattice.superlattice B d.gamma.p (fun i => (d.gamma.u i : ℤ)))
    (j : Fin n) (hj : pivot d.gamma.u = some j)
    (hj' : ((d.gamma.u j : ℕ) : ZMod d.gamma.p) ≠ 0)
    (k : ℕ) (c : Coset d) (L R : OccurrenceList (Grid.grid n d.delta))
    (hL : L.SupportedOn (Merge.childSet d.gamma.basis d.delta (radiusAt d k) c : Set _))
    (hR : R.SupportedOn (Merge.childSet d.gamma.basis d.delta (radiusAt d k) c : Set _)) :
    (Search.Terminal.reports (OccurrenceList.ofList (projected L)) (OccurrenceList.ofList (projected R))
        (label B d.gamma (canon d c)) (inside d.ell) (Search.Terminal.threshold n)).length =
      Search.terminalReportCount B d.gamma.basis d.gamma.p (fun i => (d.gamma.u i : ℤ)) j
        d.delta (radiusAt d k) d.ell (c,(L,R)) := by
  rw [Search.Terminal.reports_length_eq_reportCount, ofList_projected, ofList_projected]
  change Search.reportCount (fun x y => label B d.gamma (canon d c) x.val =
      label B d.gamma (canon d c) y.val ∧ Search.Terminal.Compatible (fun o => inside d.ell o.val) x y) L R = _
  apply Search.reportCount_congr
  intro i l
  let x := L.value i
  let y := R.value l
  let z := gridPoint d.delta (canon d c)
  have hz : z.val = canon d c := gridPoint_val (reduce_mem_grid hd.2.2.2.1 (representative d c))
  have hzc : Grid.classOf d.gamma.basis d.delta z = c :=
    (reduce_class hd.2.2.2.1 (representative d c)).trans (class_representative d c)
  obtain ⟨hx,hxc⟩ := (Merge.mem_childSet _ hd.2.1 c x).mp (hL i)
  obtain ⟨hy,hyc⟩ := (Merge.mem_childSet _ hd.2.1 c y).mp (hR l)
  have hlat (o : Grid.grid n d.delta) (hc : Grid.classOf d.gamma.basis d.delta o = c) :
      o.val - canon d c ∈ Superlattice.superlattice B d.gamma.p (fun i => (d.gamma.u i : ℤ)) := by
    rw [← hz, ← hΓ]
    exact (Grid.classOf_eq_iff ..).mp (hc.trans hzc.symm)
  have hp := (Fact.out : d.gamma.p.Prime).pos
  have hJ : (((d.gamma.u j : ℕ) : ℤ) : ZMod d.gamma.p) ≠ 0 := by simpa using hj'
  have hl : label B d.gamma (canon d c) x.val = label B d.gamma (canon d c) y.val ↔
      x.val-y.val ∈ lattice B := by
    rw [exact_label _ hB _ hp j hj _ _ (hlat x hxc), exact_label _ hB _ hp j hj _ _ (hlat y hyc)]
    rw [(ZMod.val_injective _).eq_iff, Superlattice.rootScalarLabel_eq_iff B hB _ j hJ _ _ _
      (hlat x hxc) (hlat y hyc)]
  have outer (o : Grid.grid n d.delta) (ho : o.val ∈ cube (radiusAt d k)) :
      ∀ t, o.val t ∈ Geometry.TerminalCorrelation.outerPoints d.delta (radiusAt d k) := by
    intro t
    obtain ⟨w, hw⟩ := o.property t
    unfold Geometry.TerminalCorrelation.outerPoints
    exact (Grid.mem_intervalPoints hd.2.1).mpr
      ⟨⟨w, by simpa only [Grid.point,zero_add] using hw⟩, ho t⟩
  have he (o : Grid.grid n d.delta) : inside d.ell o.val = Search.Terminal.gridInside d.ell o := by
    funext t
    simp only [inside, Search.Terminal.gridInside, neg_div]
  have hcomp := Search.Terminal.grid_compatible_iff hd.2.1 (radiusAt d k) d.ell x y (outer x hx) (outer y hy)
  change (label B d.gamma (canon d c) x.val = label B d.gamma (canon d c) y.val ∧
      Search.Terminal.Compatible (fun o => inside d.ell o.val) x y) ↔
    Search.scalarReportRel B d.gamma.p (fun i => (d.gamma.u i : ℤ)) j
      (Search.terminalRoot d.gamma.basis d.delta c).val d.delta (radiusAt d k) d.ell x y
  rw [Search.scalarReportRel_iff B d.gamma.basis hB _ j hJ hΓ _ _ _ c x y hxc hyc]
  simp only [hl, he, hcomp, Search.latticeReportRel, and_comm]

private theorem terminal_arithmetic (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 4*3^n*(2 : ℝ)^(2*h n)) :
    1 + ((Search.Terminal.threshold n : ℝ)+3)*(2*(N n : ℝ)) + t ≤ envelope n := by
  have hpow (k : ℕ) : Real.sqrt ((2 : ℝ)^k) = (Real.sqrt 2)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have hs : (Search.Terminal.threshold n : ℝ) ≤ 2*(Real.sqrt 2)^n := by
    simpa only [hpow] using (Search.Terminal.threshold_real_bounds n).2
  have hs1 : (1 : ℝ) ≤ (Real.sqrt 2)^n := one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num))
  have hL : ((Search.Terminal.threshold n : ℝ)+3)*(2*(N n : ℝ)) ≤
      20*(3 : ℝ)^n*(2 : ℝ)^(3*h n) := by
    calc
      _ ≤ (5*(Real.sqrt 2)^n)*(2*(2*(2 : ℝ)^(3*h n)*rootBase^n)) :=
        mul_le_mul (by linarith) (by linarith [(N_upper n)]) (by positivity) (by positivity)
      _ = _ := by
        have heq : (Real.sqrt 2)^n*rootBase^n = (3 : ℝ)^n := by
          rw [← mul_pow]
          congr 1
          unfold rootBase
          field_simp
        linear_combination (20*(2 : ℝ)^(3*h n))*heq
  have hp₃ : (2 : ℝ)^(3*h n) ≤ 2^(6*h n) := pow_right_mono₀ (by norm_num) (by omega)
  have hp₂ : (2 : ℝ)^(2*h n) ≤ 2^(6*h n) := pow_right_mono₀ (by norm_num) (by omega)
  have hp₀ : 1 ≤ (3 : ℝ)^n*(2 : ℝ)^(6*h n) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have h₁ := mul_le_mul_of_nonneg_left hp₃ (show 0 ≤ (20:ℝ)*3^n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hp₂ (show 0 ≤ (4:ℝ)*3^n by positivity)
  simp only [envelope, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linarith

private theorem report_arithmetic (n : ℕ) {D x : ℝ} (hD : 0 ≤ D) (hx : 0 < x)
    (hvol : D ≤ x^n*(8/9 : ℝ)^n/(2 : ℝ)^(4*h n)) :
    (N n : ℝ)^2*D/((4:ℝ)^n*x^n)*3^n ≤ 4*3^n*(2 : ℝ)^(2*h n) := by
  calc
    _ ≤ (4*(2 : ℝ)^(6*h n)*(9/2 : ℝ)^n) *
        (x^n*(8/9 : ℝ)^n/(2 : ℝ)^(4*h n))/((4:ℝ)^n*x^n)*3^n := by
      gcongr
      exact N_square_bound n
    _ = _ := by
      have h₁ : (9/2 : ℝ)^n * (8/9 : ℝ)^n = 4^n := by rw [← mul_pow]; norm_num
      have h₂ : (2 : ℝ)^(6*h n) = 2^(4*h n)*2^(2*h n) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        _ = (4*(2:ℝ)^(6*h n)/(2:ℝ)^(4*h n)*3^n) *
            (((9/2 : ℝ)^n * (8/9 : ℝ)^n)/(4 : ℝ)^n) := by field_simp <;> ring
        _ = _ := by rw [h₁,h₂,div_self (by positivity),mul_one]; field_simp

private theorem terminal_mean (a : Input) (d : GridData a.n) (hd : Admissible d) (tm : TreeMoments)
    [Fact d.gamma.p.Prime] (hscale : d.ell = chosenScale a.B a.valid)
    (hΓ : latticeSubgroup d.gamma.basis = Superlattice.superlattice a.B d.gamma.p (fun i => (d.gamma.u i : ℤ)))
    (j : Fin a.n) (hj : pivot d.gamma.u = some j)
    (hj' : (d.gamma.u j : ZMod d.gamma.p) ≠ 0)
    (hvol : covolume d.gamma.basis ≤ (d.ell : ℝ)^a.n*(8/9 : ℝ)^a.n/(2 : ℝ)^(4*h a.n)) :
    mean (idealShift d) (fun z => mean (idealBuild d (treeDepth a.n) z) (fun xs =>
      mean (idealBuild d (treeDepth a.n) z) (fun ys =>
        (terminalUnits (B := a.B) d z xs ys : ℝ≥0∞)*(units a.n : ℝ≥0∞)⁻¹))) ≤
      (envelope a.n : ℝ≥0∞)*(units a.n : ℝ≥0∞)⁻¹ := by
  letI : Finite (Coset d) := Grid.finite_gridQuotient _ hd.2.2.1 _ hd.2.1 hd.2.2.2.1
  letI : Fintype (Coset d) := Fintype.ofFinite _
  let k := treeDepth a.n
  let R := radiusAt d k
  let C := gridChildren d k
  let P := Search.rootedTerminalLaw d.gamma.basis d.delta C C
  have hm := tm a.n d a.valid.1 hd k le_rfl
  let T := Search.terminalReportCount a.B d.gamma.basis d.gamma.p (fun i => (d.gamma.u i : ℤ)) j d.delta R d.ell
  have hm' (c : Coset d) := gridChildren_moments d hd k hm c
  have hI : Search.ConditionalIntensity C (Search.terminalSites d.delta R)
      (Grid.classOf d.gamma.basis d.delta) ((N a.n : ℝ)*covolume d.gamma.basis/(2*(R : ℝ))^a.n) := by
    apply Search.ConditionalIntensity.of_conditionalMomentBounds (K := factorAt d k)
    intro c
    convert hm' c using 1
    · ext x
      rw [terminal_sites hd]
      simp only [Finset.mem_filter, R]
    · rfl
  have hell : (d.ell : ℝ) ≤ shortestLength a.B := by
    rw [hscale]
    exact (chosenScale_spec a.B a.valid).2.1
  have hJ : (((d.gamma.u j : ℕ) : ℤ) : ZMod d.gamma.p) ≠ 0 := by simpa using hj'
  have hreports := Search.expect_terminalReportCount_cost a.B d.gamma.basis a.valid.2 hd.2.2.1
    _ j hJ hΓ d.delta R d.ell hd.2.1 (terminal_aligned hd k) hd.1 (ell_le_radius d hd k) hd.2.2.2.1
    (fun _ hw hne => hell.trans (shortestLength_le_infNorm hw hne)) C C (N a.n) hI hI
  have hreports' : P.expect (fun s => (T s : ℝ)) ≤ 4*3^a.n*(2 : ℝ)^(2*h a.n) :=
    hreports.trans (report_arithmetic a.n (covolume_nonneg _) (by exact_mod_cast hd.1) hvol)
  rw [root_means d hd k hm, mean_mul_right]
  apply mul_le_mul_of_nonneg_right _ zero_le
  change mean P.pmf (fun s => (terminalUnits (B := a.B) d (canon d s.1) (projected s.2.1) (projected s.2.2) : ℝ≥0∞)) ≤ _
  rw [mean, ← ofReal_expect_nat, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  let f := fun s : Coset d × (OccurrenceList (Grid.grid a.n d.delta) × OccurrenceList (Grid.grid a.n d.delta)) =>
    (1 : ℝ) + ((Search.Terminal.threshold a.n : ℝ)+3)*((s.2.1.length : ℝ)+s.2.2.length) + (T s : ℝ)
  have hf : P.expect (fun s => (terminalUnits (B := a.B) d (canon d s.1) (projected s.2.1) (projected s.2.2) : ℝ)) =
      P.expect f := by
    apply FiniteLaw.expect_congr
    rintro ⟨c,L,M⟩ hmem
    have hmem' := (FiniteLaw.mem_support ..).mp hmem
    change (c,L,M) ∈ ((Grid.uniformPMF (Coset d)).bind (fun c =>
      (((C c).prod (C c)).pmf).map (fun lm => (c,lm)))).support at hmem'
    obtain ⟨c',_,hm⟩ := (PMF.mem_support_bind_iff ..).mp hmem'
    obtain ⟨⟨l,m⟩,hlm,h⟩ := (PMF.mem_support_map_iff ..).mp hm
    cases h
    rw [PMF.mem_support_iff, FiniteLaw.prod_pmf_apply, mul_ne_zero_iff] at hlm
    have hL := (hm' c).supported L ((FiniteLaw.mem_support ..).mpr ((PMF.mem_support_iff ..).mpr hlm.1))
    have hM := (hm' c).supported M ((FiniteLaw.mem_support ..).mpr ((PMF.mem_support_iff ..).mpr hlm.2))
    dsimp only [terminalUnits,f]
    rw [reports_eq a.B a.valid.2 d hd hΓ j hj hj' k c L M hL hM]
    simp [projected,OccurrenceList.toList,T,R]
  rw [hf]
  obtain ⟨m,hmpos,_,hmR⟩ := radius_six d hd k
  have hN := Search.Internal.grid_average_child_length d.gamma.basis hd.2.2.1 hd.2.1 hd.2.2.2.1
    m hmpos hmR (N a.n) C (fun c => Search.Internal.countIntensity_of_momentBounds (hm' c))
  have h1 : P.expect (fun s => (s.2.1.length : ℝ)) = N a.n := by
    dsimp only [P]
    rw [Search.rootedTerminalLaw, FiniteLaw.expect_bind]
    simp only [FiniteLaw.expect_map, FiniteLaw.expect_prod, Function.comp_apply, FiniteLaw.expect_const]
    rw [FiniteLaw.expect_uniform _ (Grid.uniformPMF_apply _)]
    exact hN
  have h2 : P.expect (fun s => (s.2.2.length : ℝ)) = N a.n := by
    dsimp only [P]
    rw [Search.rootedTerminalLaw, FiniteLaw.expect_bind]
    simp only [FiniteLaw.expect_map, FiniteLaw.expect_prod, Function.comp_apply, FiniteLaw.expect_const]
    rw [FiniteLaw.expect_uniform _ (Grid.uniformPMF_apply _)]
    exact hN
  simp only [f, FiniteLaw.expect_add, FiniteLaw.expect_const_mul, FiniteLaw.expect_const, h1,h2]
  rw [← two_mul]
  exact terminal_arithmetic a.n (FiniteLaw.expect_nonneg _ (fun _ _ => by positivity)) hreports'

end WorkLoss
end LinftySVP.Layered.Main
