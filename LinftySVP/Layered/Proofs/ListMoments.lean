import LinftySVP.Layered.Proofs.ResourceProbability
import LinftySVP.Layered.Proofs.LeafProposalBound

/-! A list guard stops at the first excess occurrence. The remaining
uncapped retention trials can only increase the length. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Model LossProbability StopProbability ResourceProbability Moments
open scoped Classical ENNReal BigOperators

namespace ListLoss

private theorem append_ok {n : ℕ} (xs : List (Vec n)) (x : Vec n) (h : xs.length < Lcap n) :
    appendEntry xs x = .ok (x::xs) := by
  simp [appendEntry, appendBelow, guardList, h, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem leaf_safe {n : ℕ} (S : ℕ) (d : GridData n) (z : Vec n)
    (hn : 1 ≤ n) (hd : 0 < d.ell) : avoids (leaf S d z) .list := by
  let C := ⌈proposals d⌉₊
  have hC : C ≤ Lcap n := by
    have hp : 3 ≤ 2^(2*h n) := (by decide : 3 ≤ 2^2).trans
      (Nat.pow_le_pow_right (by decide) (by have := h_ge_two n; omega))
    exact (LeafProposalBound.proposals_le d hn hd).trans (by
      change 3*N n ≤ N n * 2^(2*h n)
      rw [Nat.mul_comm 3]
      exact Nat.mul_le_mul_left _ hp)
  let loop : ℕ → Comp (Answer (List (Vec n))) :=
    Nat.rec (costed 3 (.ok [])) (fun _ acc => andThen acc (leafStep S d z))
  have one (xs : List (Vec n)) (h : xs.length < Lcap n) :
      avoids (leafStep S d z xs) .list ∧
      ∀ ys, .ok ys ∈ (leafStep S d z xs).value.support → ys.length ≤ xs.length+1 := by
    unfold leafStep
    constructor
    · apply avoids_andThen (uniform_avoids (by decide))
      intro a _
      apply avoids_pay
      split
      · apply avoids_andThen (bernoulli_avoids _ _ (by decide))
        intro b _
        apply avoids_costed
        cases b <;> simp [append_ok _ _ h]
      · exact avoids_pure (by simp)
    · intro ys hy
      obtain ⟨a, _, ha⟩ := andThen_ok hy
      rw [Comp.value_pay] at ha
      split at ha
      · obtain ⟨b, _, hb⟩ := andThen_ok ha
        cases b <;> simp [append_ok _ _ h] at hb <;> simp [hb]
      · simp only [Comp.value_pure, PMF.mem_support_pure_iff, Except.ok.injEq] at ha
        subst ys
        omega
  have hloop (t : ℕ) (ht : t ≤ C) :
      avoids (loop t) .list ∧ ∀ ys, .ok ys ∈ (loop t).value.support → ys.length ≤ t := by
    induction t with
    | zero =>
      exact ⟨avoids_costed _ (by simp), fun ys hy => by simpa [loop] using hy⟩
    | succ t ih =>
      obtain ⟨hl, hlen⟩ := ih (by omega)
      have hlt (xs : List (Vec n)) (hx : .ok xs ∈ (loop t).value.support) :
          xs.length < Lcap n := by have := hlen xs hx; omega
      refine ⟨avoids_andThen hl (fun xs hx => (one xs (hlt xs hx)).1), ?_⟩
      intro ys hy
      obtain ⟨xs, hx, hys⟩ := andThen_ok hy
      exact ((one xs (hlt xs hx)).2 ys hys).trans (by have := hlen xs hx; omega)
  intro h
  rw [leaf, value_mapC] at h
  obtain ⟨o, ho, he⟩ := (PMF.mem_support_map_iff ..).mp h
  cases o with
  | error i =>
    change Except.error i = Except.error Stop.list at he
    cases he
    exact (hloop C le_rfl).1 ho
  | ok ys => cases he

private theorem coin_atom (q : ℚ) (s : ℕ) (b : Bool) :
    (bernoulli q s).value (.ok b) ≤ idealCoin q b := by
  have h := drawn_event_le q.den s 2 q.den_pos (fun x => decide (x < q.num.natAbs)) {b}
  have he : okEvent ({b} : Set Bool) = {.ok b} := by ext o; cases o <;> simp
  rwa [he, PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_singleton] at h

private def extend {n : ℕ} (q₀ R r : ℚ) (ps : List (Vec n × Vec n))
    (zs : List (Vec n)) : PMF (List (Vec n)) :=
  match ps with
  | [] => PMF.pure zs
  | (x,y)::ps =>
    if eligible R r x y then (idealCoin q₀).bind fun keep =>
      extend q₀ R r ps (if keep then zs ++ [x-y] else zs)
    else extend q₀ R r ps zs

private theorem extend_support {n : ℕ} (q₀ R r : ℚ) (ps : List (Vec n × Vec n))
    (zs ls : List (Vec n)) (h : ls ∈ (extend q₀ R r ps zs).support) :
    zs.length ≤ ls.length := by
  induction ps generalizing zs with
  | nil =>
    simp only [extend, PMF.mem_support_pure_iff] at h
    simp [h]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [extend] at h
    split at h
    · obtain ⟨b, _, hb⟩ := (PMF.mem_support_bind_iff ..).mp h
      have hlen := ih _ hb
      cases b <;> simp at hlen <;> omega
    · exact ih _ h

private def overflow {n : ℕ} : Set (List (Vec n)) := {xs | Lcap n < xs.length}

private theorem scan_le {n : ℕ} (S : ℕ) (R r : ℚ) (ps : List (Vec n × Vec n))
    (left : ℕ) (xs : List (Vec n)) :
    risk (mergeScan S R r ps left xs) .list ≤
      (extend (q n) R r ps xs.reverse).toOuterMeasure overflow := by
  induction ps generalizing left xs with
  | nil => exact (risk_eq_zero (avoids_costed _ (by simp))).le.trans (zero_le)
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [mergeScan, mergeScanWith]
    cases g : guardWork left (overhead n S) with
    | error e =>
      rw [risk_eq_zero (avoids_costed _ (fun h => guardWork_ne_error _ _
        (by decide : Stop.list ≠ .work) (g.trans (congrArg Except.error (Except.error.inj h)))))]
      exact zero_le
    | ok rem =>
      rw [risk_pay, extend]
      by_cases hxy : eligible R r x y
      · rw [ite_eq_left hxy, ite_eq_left hxy, PMF.toOuterMeasure_bind_apply]
        refine (andThen_le (bernoulli (q n) (attempts n S)) (idealCoin (q n)) _ .list
          (fun keep => (extend (q n) R r ps (if keep then xs.reverse ++ [x-y] else xs.reverse)).toOuterMeasure overflow)
          (coin_atom _ _) ?_).trans ?_
        · intro keep _
          cases keep
          · exact ih rem xs
          · by_cases hfit : xs.length < Lcap n
            · have ha := append_ok xs (x-y) hfit
              change appendBelow (Lcap n) xs (x-y) = _ at ha
              simp only [ite_true, ha]
              simpa only [mergeScan, List.reverse_cons] using ih rem ((x-y)::xs)
            · have ha : appendBelow (Lcap n) xs (x-y) = .error .list := by
                simp [appendBelow, guardList, hfit, Bind.bind, Except.bind]
              simp only [ite_true, ha]
              have hall : (extend (q n) R r ps (xs.reverse ++ [x-y])).toOuterMeasure overflow = 1 := by
                apply measure_of_support
                intro ls hs
                have hlen := extend_support _ _ _ _ _ _ hs
                simp only [List.length_append, List.length_reverse, List.length_singleton] at hlen
                exact (show Lcap n < ls.length by omega)
              rw [hall]
              exact measure_le_one _ _
        · rw [risk_eq_zero (bernoulli_avoids _ _ (by decide : Stop.list ≠ .random)), zero_add]
          exact le_rfl
      · rw [ite_eq_right hxy, ite_eq_right hxy]
        exact ih rem xs

private theorem fold_extend {n : ℕ} (q₀ R r : ℚ) (ps : List (Vec n × Vec n))
    (p : PMF (List (Vec n))) :
    (ps.foldl (fun acc (x,y) =>
      if eligible R r x y then acc.bind fun zs =>
        (idealCoin q₀).map (fun keep => if keep then zs ++ [x-y] else zs)
      else acc) p) = p.bind (extend q₀ R r ps) := by
  induction ps generalizing p with
  | nil => simp [extend]
  | cons xy ps ih =>
    obtain ⟨x,y⟩ := xy
    rw [List.foldl_cons, ih]
    by_cases hxy : eligible R r x y
    · have he : extend q₀ R r ((x,y)::ps) = fun zs => (idealCoin q₀).bind
          (fun keep => extend q₀ R r ps (if keep then zs ++ [x-y] else zs)) := by
        funext zs
        rw [extend, ite_eq_left hxy]
      rw [he]
      simp only [hxy, ite_true, PMF.bind_bind, PMF.bind_map]
      rfl
    · have he : extend q₀ R r ((x,y)::ps) = extend q₀ R r ps := by
        funext zs
        rw [extend, ite_eq_right hxy]
      rw [he]
      simp only [hxy, ite_false]

private theorem merge_le {n : ℕ} (S : ℕ) (d : GridData n) (j : ℕ) (xs ys : List (Vec n)) :
    risk (merge S d j xs ys) .list ≤ (idealMerge d j xs ys).toOuterMeasure overflow := by
  let R := rationalWidth n d.ell (j+1)
  let r := rationalWidth n d.ell j
  let L := OccurrenceList.ofList xs
  let T := OccurrenceList.ofList ys
  let ps := (Search.InternalWork.candidatePairIds L T (ternary R)).map
    (fun (ij : L.ID × T.ID) => (L.value ij.1, T.value ij.2))
  have hi : idealMerge d j xs ys = extend (q n) R r ps [] := by
    rw [show extend (q n) R r ps [] = (PMF.pure []).bind (extend (q n) R r ps) by simp]
    rw [← fold_extend]
    simp only [idealMerge, ps, List.foldl_map, Function.comp_def, R, r, L, T]
  rw [hi]
  unfold merge reserved
  dsimp only
  split
  · rename_i e h
    rw [risk_eq_zero (avoids_costed _ (fun h' => guardWork_ne_error _ _
      (by decide : Stop.list ≠ .work) (h.trans (congrArg Except.error (Except.error.inj h')))))]
    exact zero_le
  · rw [risk_pay]
    exact scan_le S R r ps _ []

open private canon from LinftySVP.Layered.Proofs.ResourceProbability

open private gridChildren gridChildren_projected gridChildren_moments projected
  representative diff_reduce_mem idealBuild_congr_coset radius_aligned radius_pos idealShift_grid
  from LinftySVP.Layered.Proofs.MergeMoments
open private ofReal_expect_nat from LinftySVP.Layered.Proofs.ExtractionMoments

private theorem mean_length {a : Input} (d : GridData a.n) (hd : Admissible d)
    (tm : TreeMoments) (j : ℕ) (hj : j ≤ treeDepth a.n) :
    mean (idealShift d) (fun z => mean (idealBuild d j z) (fun xs => (xs.length : ℝ≥0∞))) = N a.n := by
  letI : Finite (Coset d) := Grid.finite_gridQuotient _ hd.2.2.1 _ hd.2.1 hd.2.2.2.1
  letI : Fintype (Coset d) := Fintype.ofFinite _
  let child := gridChildren d j
  let unif : FiniteLaw (Coset d) := FiniteLaw.ofFintype (Grid.uniformPMF (Coset d))
  let P := unif.bind child
  have hMom := tm a.n d a.valid.1 hd j hj
  obtain ⟨m,hm⟩ := radius_aligned d hd j
  have hmp : 0 < m := by
    have hp := radius_pos d hd j
    by_contra! hz
    have h0 : m = 0 := by omega
    simp [h0,hm] at hp
  have hI := Search.Internal.grid_average_child_length d.gamma.basis hd.2.2.1 hd.2.1 hd.2.2.2.1
    m hmp hm (N a.n) child (fun c =>
      Search.Internal.countIntensity_of_momentBounds (gridChildren_moments d hd j hMom c))
  have hExp : P.expect (fun L => (L.length : ℝ)) = (N a.n : ℝ) := by
    dsimp only [P]
    rw [FiniteLaw.expect_bind]
    dsimp only [unif]
    rw [FiniteLaw.expect_uniform _ (Grid.uniformPMF_apply _)]
    exact hI
  have hrhs : mean P.pmf (fun L => (L.length : ℝ≥0∞)) = N a.n := by
    rw [mean, ← ofReal_expect_nat, hExp, ENNReal.ofReal_natCast]
  rw [← hrhs, shift_uniform d hd, mean_map]
  change mean unif.pmf _ = mean (unif.pmf.bind (fun c => (child c).pmf)) _
  rw [mean_bind]
  congr 1
  funext c
  have h := gridChildren_projected d j c hd.2.2.2.1 (hMom _ (representative d c).property)
  have hcoset : idealBuild d j (canon d c) = idealBuild d j (representative d c).val := by
    apply idealBuild_congr_coset d hd.2.2.1 j
    rw [← neg_sub]
    exact (latticeSubgroup d.gamma.basis).neg_mem (diff_reduce_mem _ _)
  rw [hcoset, ← h, mean_map]
  congr 1
  funext L
  simp [projected, OccurrenceList.toList]

private theorem overflow_mean {a : Input} (d : GridData a.n) (hd : Admissible d)
    (tm : TreeMoments) (j : ℕ) (hj : j ≤ treeDepth a.n) :
    mean (idealShift d) (fun z => (idealBuild d j z).toOuterMeasure overflow) ≤
      (N a.n : ℝ≥0∞) * (Lcap a.n : ℝ≥0∞)⁻¹ := by
  have h : ((idealShift d).bind (idealBuild d j)).toOuterMeasure overflow ≤ _ :=
    markov ((idealShift d).bind (idealBuild d j)) List.length (Lcap a.n)
      (Implementation.ClosureThreshold.Lmax_pos a.n)
  rw [PMF.toOuterMeasure_bind_apply, mean_bind, mean_length d hd tm j hj] at h
  exact h

private theorem tree_list_le (a : Input) (d : GridData a.n) (hd : Admissible d)
    (tm : TreeMoments) (tc : TreeComparison) :
    mean (idealShift d) (fun z => risk (build a.S d (treeDepth a.n) z) .list) ≤
      ↑(2^treeDepth a.n-1 : ℕ) * ((N a.n : ℝ≥0∞) * (Lcap a.n : ℝ≥0∞)⁻¹) := by
  apply build_average hd tc .list (by decide) _ (fun z =>
    risk_eq_zero (leaf_safe a.S d z a.valid.1 hd.1))
      (fun k _ xs ys => (idealMerge d (treeDepth a.n-(k+1)) xs ys).toOuterMeasure overflow)
  · intro k _ z hz xs ys
    exact merge_le a.S d _ xs ys
  · intro k hk
    refine le_trans (le_of_eq ?_) (overflow_mean d hd tm (k+1) hk)
    apply mean_congr
    intro z hz
    rw [idealBuild, PMF.toOuterMeasure_bind_apply]
    apply tsum_congr
    intro c
    congr 1
    rw [PMF.toOuterMeasure_bind_apply]
    apply tsum_congr
    intro xs
    congr 1
    rw [PMF.toOuterMeasure_bind_apply]
    rfl
  · exact le_rfl

private theorem cap_budget (n : ℕ) (hn : 1 ≤ n) :
    2 * (↑(2^treeDepth n-1 : ℕ) * ((N n : ℝ≥0∞) * (Lcap n : ℝ≥0∞)⁻¹)) ≤ 1/36 := by
  have hQ : 2*(2^treeDepth n-1) ≤ Q n := by
    rw [treeDepth_eq, Q, pow_add]
    norm_num
    omega
  have hpow : Q n * 36 ≤ 2^(2*h n) := by
    have ha : 36 ≤ (n+2)^10 := (by decide : 36 ≤ 3^10).trans
      (Nat.pow_le_pow_left (by omega) _)
    exact ((Nat.mul_le_mul_left _ ha).trans (parameter_le_two_pow_h n)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hN : (0 : ℝ) < N n := by exact_mod_cast N_pos n
  have hC : (Lcap n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Implementation.ClosureThreshold.Lmax_pos n).ne'
  have hInv := ENNReal.inv_ne_top.mpr hC
  refine (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by simp)
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) hInv))) (by finiteness)).mp ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_div, ENNReal.toReal_one]
  change _ ≤ (1 : ℝ) / 36
  have hCap' : (Lcap n : ℝ) = (N n : ℝ)*2^(2*h n) := by exact_mod_cast rfl
  rw [hCap']
  have hright : (Q n : ℝ)*36 ≤ 2^(2*h n) := by exact_mod_cast hpow
  calc
    _ ≤ (Q n : ℝ) * ((N n : ℝ) * ((N n : ℝ)*2^(2*h n))⁻¹) := by
      rw [← mul_assoc (2 : ℝ) (↑(2^treeDepth n-1 : ℕ))]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (by positivity)
    _ = (Q n : ℝ) / 2^(2*h n) := by field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith

end ListLoss
end LinftySVP.Layered.Main
