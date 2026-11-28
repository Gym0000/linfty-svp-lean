import LinftySVP.Layered.Proofs.QuotientUniform
import LinftySVP.Algorithm.Leaf

/-! The exact leaf law and its ordered occurrence moments. -/

noncomputable section

namespace LinftySVP.Layered.Main

open Algorithm Model Moments
open scoped Classical ENNReal BigOperators

private theorem basis_mulVec_coordinates {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    (x : Vec n) : B.mulVec (Grid.basisCoordinates B hB x) = x := by
  funext i
  have hs := congrFun ((Grid.rationalVectorBasis B hB).sum_repr x) i
  simpa only [Grid.basisCoordinates, Module.Basis.equivFun_apply, Matrix.mulVec, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Grid.rationalVectorBasis_apply, mul_comm] using hs

private theorem basisCoordinates_eq_inverse {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    (x : Vec n) : Grid.basisCoordinates B hB x = (rationalInverse B).mulVec x := by
  calc
    _ = B⁻¹.mulVec (B.mulVec (Grid.basisCoordinates B hB x)) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
        Matrix.one_mulVec]
    _ = _ := by rw [basis_mulVec_coordinates, rationalInverse_eq]

private theorem reduceCoset_round {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    (x c : Vec n) : x - reduceCoset B (x - c) = Grid.floorCosetPart B hB c x := by
  simp only [reduceCoset, Grid.floorCosetPart, Grid.floorLatticePart, Grid.floorCoordinates,
    basisCoordinates_eq_inverse B hB, latticeMap_apply]
  abel

private theorem fundamentalCell_coordinate_bound {n : ℕ} (B : RationalBasis n)
    (hB : B.det ≠ 0) {F : ℚ} (hF : (Superlattice.exactColumnRadius B : ℚ) ≤ F)
    (x : Vec n) (hx : x ∈ Grid.fundamentalCell B hB) (i : Fin n) :
    -F ≤ x i ∧ x i ≤ F := by
  let u (j : Fin n) : ℝ := Grid.basisCoordinates B hB x j
  have hu (j : Fin n) : u j ∈ Set.Ico (0 : ℝ) 1 := by
    change (0 : ℝ) ≤ (Grid.basisCoordinates B hB x j : ℝ) ∧
      (Grid.basisCoordinates B hB x j : ℝ) < 1
    exact_mod_cast hx j
  have he : (realBasis B).mulVec u = fun j => (x j : ℝ) := by
    funext j
    have hj := congrFun (basis_mulVec_coordinates B hB x) j
    change (∑ k, B j k * Grid.basisCoordinates B hB x k) = x j at hj
    change (∑ k, (B j k : ℝ) * (Grid.basisCoordinates B hB x k : ℝ)) = (x j : ℝ)
    exact_mod_cast hj
  have hFr : Preprocessing.columnRadius B ≤ (F : ℝ) := by
    rw [← Superlattice.exactColumnRadius_eq]
    exact_mod_cast hF
  have h := Preprocessing.cellPoint_norm_le_columnRadius B u hu
  rw [he] at h
  have hi := (pi_norm_le_iff_of_nonneg (Preprocessing.columnRadius_nonneg B)).mp h i
  change ‖(x i : ℝ)‖ ≤ _ at hi
  rw [Real.norm_eq_abs] at hi
  exact abs_le.mp (by exact_mod_cast hi.trans hFr)

private theorem leafBox_aligned {n : ℕ} {d : GridData n} (hd : Admissible d) :
    ∃ b : ℤ, (rationalWidth n d.ell (treeDepth n) + fmax n d.ell) / d.delta = b := by
  obtain ⟨_, hδ, _, _, _, ⟨u, hu⟩, hw, _⟩ := hd
  obtain ⟨v, hv⟩ := hw (treeDepth n) le_rfl
  let a : ℕ := 4 * n ^ 2 * transferenceFactor n * reductionFactor n
  have hF : fmax n d.ell = (a : ℚ) * d.ell := by
    simp only [a, fmax, fmaxWith, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hL := (div_eq_iff (mul_ne_zero (by norm_num) hδ.ne')).mp hu
  refine ⟨6 * v + 2 * (a : ℤ) * u, (div_eq_iff hδ.ne').mpr ?_⟩
  push_cast
  rw [hF, (div_eq_iff (mul_ne_zero (by norm_num) hδ.ne')).mp hv, hL]
  ring

private theorem idealCoin_eq_rationalBernoulli {q : ℚ} (hq : 0 ≤ q) :
    idealCoin q = Random.rationalBernoulli q.num.toNat q.den q.den_pos := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hnat : q.num.natAbs = q.num.toNat := by omega
  have hu : @Grid.uniformPMF (Fin q.den) _ ⟨⟨0, q.den_pos⟩⟩ =
      Random.uniformFin q.den q.den_pos := by
    apply PMF.ext
    intro i
    simp only [Grid.uniformPMF_apply, Fintype.card_fin, Random.uniformFin,
      FasterSVP.GDD26.uniformFin_apply]
  rw [idealCoin, idealIndex_eq_map_fin q.den_pos, PMF.map_comp, hu,
    Random.rationalBernoulli, hnat]
  rfl

private def leafRound {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0) (δ R F : ℚ)
    (hgrid : latticeSubgroup B ≤ Grid.grid n δ) (c : Grid.grid n δ) :
    ↥(leafDomain (n := n) δ R F) → Option (Vec n) :=
  fun w => (leafRoundedProposal B hB δ R hgrid c w.val).map Subtype.val

private theorem leafTrial_eq {n m : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    {δ R F : ℚ} (hδ : 0 < δ) (hgrid : latticeSubgroup B ≤ Grid.grid n δ)
    (hm : 0 < m) (halign : 2 * (R + F) = m * δ)
    {b : ℤ} (hoff : ⌈-(R + F) / δ⌉ = -b) (c : Grid.grid n δ) (coin : FiniteLaw Bool) :
    ((idealIndex (m ^ n)).bind fun a =>
      let x : Vec n := fun i => δ * ((digit m a i.val : ℤ) - b)
      let y := x - reduceCoset B (x - (c : Vec n))
      if y ∈ cube R then coin.pmf.map (fun keep => if keep then some y else none)
      else PMF.pure none) =
      (retainedProposal (leafUniformLaw hδ m hm halign) coin (leafRound B hB δ R F hgrid c)).pmf := by
  let _ : Nonempty (Fin (m ^ n)) := ⟨⟨0, pow_pos hm n⟩⟩
  let _ := (leafDomain_nonempty (n := n) hδ m hm halign).to_subtype
  let e := finFunctionFinEquiv.symm.trans (leafBoxIndexEquiv (n := n) hδ m halign)
  have hu : (Grid.uniformPMF (Fin (m ^ n))).map e = (leafUniformLaw hδ m hm halign).pmf :=
    Grid.uniformPMF_map_equiv e
  rw [idealIndex_eq_map_fin (pow_pos hm n), PMF.bind_map]
  simp only [retainedProposal, FiniteLaw.prod, FiniteLaw.map, FiniteLaw.bind, PMF.map_bind,
    PMF.map_comp]
  change _ = (leafUniformLaw hδ m hm halign).pmf.bind _
  rw [← hu, PMF.bind_map]
  apply congrArg ((Grid.uniformPMF (Fin (m ^ n))).bind)
  funext a
  have hx : (fun i : Fin n => δ * ((digit m a.val i.val : ℤ) - b)) =
      (((e a).val : Grid.grid n δ) : Vec n) := by
    funext i
    change δ * ((digit m a.val i.val : ℤ) - b) =
      δ * ((⌈-(R + F) / δ⌉ + (digit m a.val i.val : ℤ) : ℤ) : ℚ)
    rw [hoff]
    push_cast
    ring
  simp only [Function.comp_apply, hx, reduceCoset_round B hB]
  let y := Grid.floorCosetPoint B hB δ hgrid c (e a).val
  change (if (y : Vec n) ∈ cube R then
    coin.pmf.map (fun keep => if keep then some (y : Vec n) else none) else PMF.pure none) =
    coin.pmf.map (fun keep => if keep then
      ((if (y : Vec n) ∈ cube R then some y else none).map Subtype.val) else none)
  by_cases hy : (y : Vec n) ∈ cube R
  · simp only [ite_eq_left hy, Option.map_some]
  · rw [ite_eq_right hy, ite_eq_right hy]
    change PMF.pure none = coin.pmf.map (fun keep => if keep then none else none)
    simp only [ite_self]
    exact (PMF.map_const _ _).symm

/-- The model appends each retained occurrence. The existing trial law prepends it.
Reversing the occurrence list and commuting the two independent draws gives the
model's ordered output law. -/
private theorem appendTrials_eq {α : Type*} (p : FiniteLaw (Option α)) (M : ℕ) :
    Nat.rec (PMF.pure ([] : List α))
      (fun _ prev => prev.bind fun xs => p.pmf.map fun o => xs ++ o.toList) M =
    (independentTrials p M).pmf.map (fun L => L.toList.reverse) := by
  induction M with
  | zero =>
    simp only [independentTrials, FiniteLaw.pure, PMF.pure_map]
    rfl
  | succ M ih =>
    change ((Nat.rec (motive := fun _ => PMF (List α)) (PMF.pure []) (fun _ prev =>
      prev.bind fun xs => p.pmf.map fun o => xs ++ o.toList) M).bind _) = _
    rw [ih]
    simp only [independentTrials, FiniteLaw.prod, FiniteLaw.map, FiniteLaw.bind,
      PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp only [PMF.map]
    rw [PMF.bind_comm (independentTrials p M).pmf p.pmf]
    apply congrArg p.pmf.bind
    funext o
    apply congrArg (independentTrials p M).pmf.bind
    funext L
    cases o with
    | none => simp [OccurrenceList.pushOption]
    | some x =>
      simp [OccurrenceList.pushOption, OccurrenceList.toList, OccurrenceList.prepend, List.ofFn_succ]

private theorem count_ofFn {α : Type*} [BEq α] [LawfulBEq α] (k : ℕ) (f : Fin k → α) (x : α) :
    (List.ofFn f).count x = ∑ i, if f i = x then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp only [beq_iff_eq]
    exact Nat.add_comm _ _

private theorem count_output {α : Type*} [BEq α] [LawfulBEq α] (L : OccurrenceList α) (x : α) :
    L.toList.reverse.count x = L.count x := by
  rw [List.count_reverse, OccurrenceList.toList, count_ofFn, OccurrenceList.count_eq_sum]

private theorem pairCount_output {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (L : OccurrenceList α) (x y : α) :
    L.toList.reverse.count x * (L.toList.reverse.count y - if x = y then 1 else 0) =
      L.pairCount x y := by
  rw [count_output, count_output, OccurrenceList.pairCount_eq_nat_sub]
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

private theorem expect_mapped_nat {α β : Type*} (p : FiniteLaw α) (f : α → β) (g : β → ℕ) :
    (∑' b, (p.pmf.map f) b * (g b : ℝ≥0∞)) =
      ENNReal.ofReal (p.expect fun a => (g (f a) : ℝ)) := by
  change (∑' b, (p.map f).pmf b * (g b : ℝ≥0∞)) = _
  rw [← ofReal_expect_nat, FiniteLaw.expect_map]
  rfl

private theorem firstMoment_output {α : Type*} [BEq α] [LawfulBEq α] (L : RandomList α) (x : α) :
    (∑' xs, (L.pmf.map fun K => K.toList.reverse) xs * (xs.count x : ℝ≥0∞)) =
      ENNReal.ofReal (firstMoment L x) := by
  rw [expect_mapped_nat, firstMoment]
  simp only [count_output]

private theorem factorialMoment_output {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (L : RandomList α) (x y : α) :
    (∑' xs, (L.pmf.map fun K => K.toList.reverse) xs * (xs.count x : ℝ≥0∞) *
      ((xs.count y - if x = y then 1 else 0 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (factorialMoment L x y) := by
  simp_rw [mul_assoc, ← Nat.cast_mul]
  rw [expect_mapped_nat, factorialMoment]
  simp only [pairCount_output]

theorem leafMoments_holds : ∀ (n : ℕ) (d : GridData n), 1 ≤ n → Admissible d →
    ∀ c ∈ Grid.grid n d.delta, MomentsAt d 0 c := by
  intro n d _ hd c hc
  obtain ⟨z, hz⟩ := leafBox_aligned hd
  obtain ⟨hEll, hδ, hB, hgrid, hRadius, _⟩ := hd
  let B := d.gamma.basis
  let R := rationalWidth n d.ell (treeDepth n)
  let F := fmax n d.ell
  let b := ⌈(R + F) / d.delta⌉
  let m := (2 * b).toNat
  let g : Grid.grid n d.delta := ⟨c, hc⟩
  have hR : 0 < R := by
    dsimp only [R, rationalWidth, rationalEta]
    positivity
  have hF : 0 ≤ F := by
    dsimp only [F, fmax, fmaxWith]
    positivity
  have hbval : (b : ℚ) = (R + F) / d.delta := by
    change (R + F) / d.delta = (z : ℚ) at hz
    simp only [b, hz, Int.ceil_intCast]
  have hb : 0 < b := by exact_mod_cast (hbval ▸ div_pos (add_pos_of_pos_of_nonneg hR hF) hδ)
  have halign : 2 * (R + F) = m * d.delta := by
    have hmq : (m : ℚ) = 2 * (b : ℚ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega))
    rw [hmq, (div_eq_iff hδ.ne').mp hbval.symm]
    ring
  have hoff : ⌈-(R + F) / d.delta⌉ = -b := by
    rw [neg_div, ← hbval, ← Int.cast_neg, Int.ceil_intCast]
  have hN : (0 : ℝ) < N n := by exact_mod_cast N_pos n
  have hV : 0 < (2 * ((R : ℝ) + F)) ^ n := by positivity
  have hBox : 0 < (2 * (R : ℝ)) ^ n := by positivity
  let M := leafProposalCount (N n) ((2 * ((R : ℝ) + F)) ^ n) ((2 * (R : ℝ)) ^ n)
  let q := leafRetention (N n) ((2 * ((R : ℝ) + F)) ^ n) ((2 * (R : ℝ)) ^ n)
  have hq := leafRetention_mem_unitInterval hN hV hBox
  let coin := leafCoin q hq.1 hq.2
  let p := leafUniformLaw (n := n) hδ m (by omega) halign
  let round := leafRound B hB d.delta R F hgrid g
  let L := Algorithm.idealLeaf p coin round M
  have hproposals : proposals d = (N n : ℚ) * (2 * (R + F)) ^ n / (2 * R) ^ n := by
    change (N n : ℚ) * ((R + F) / R) ^ n = _
    rw [mul_div_assoc, ← div_pow, mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]
  have hcount : ⌈proposals d⌉₊ = leafRationalCount (n := n) (N n) R F := by
    rw [hproposals, leafRationalCount]
  have hM : ⌈proposals d⌉₊ = M := hcount.trans (leafRationalCount_eq (N n) R F)
  have hret : proposals d / (⌈proposals d⌉₊ : ℕ) = leafRationalRetention (n := n) (N n) R F := by
    rw [hcount, hproposals, div_div, leafRationalRetention, mul_comm ((2 * R) ^ n)]
  have hcoin : idealCoin (proposals d / (⌈proposals d⌉₊ : ℕ)) = coin.pmf := by
    rw [hret, idealCoin_eq_rationalBernoulli (leafRationalRetention_bounds (N n) (N_pos n) hR hF).1]
    refine (leafRetention_coin_eq (N n) (N_pos n) hR hF).trans ?_
    apply PMF.ext
    intro keep
    simp only [coin, q, leafCoin, FiniteLaw.ofFintype, PMF.ofFintype_apply, leafRationalRetention_cast]
  have hLaw : Model.idealLeaf d c = L.pmf.map (fun K => K.toList.reverse) := by
    unfold Model.idealLeaf
    dsimp only
    rw [hcoin, leafTrial_eq B hB hδ hgrid (by omega) halign hoff g coin, hM]
    exact appendTrials_eq _ _
  let valid : Set (Vec n) := {x | x ∈ cube R ∧ x - c ∈ lattice B}
  have hlegal (w : ↥(leafDomain (n := n) d.delta R F)) (y : Vec n)
      (hy : round w = some y) : y ∈ valid := by
    change (leafRoundedProposal B hB d.delta R hgrid g w.val).map Subtype.val = some y at hy
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hy
    have hp := leafRoundedProposal_legal B hB d.delta R hgrid g w.val y' hy'
    exact ⟨hp.1, (Grid.classOf_eq_iff _ _ _ _).mp hp.2⟩
  have hmass (x : Vec n) (hx : x ∈ valid) :
      let _ : DecidableEq (Vec n) := Classical.decEq _
      p.expect (fun w => if round w = some x then 1 else 0) =
        covolume B / (2 * ((R : ℝ) + F)) ^ n := by
    dsimp only
    have hxg : x ∈ Grid.grid n d.delta := by
      simpa only [sub_add_cancel] using (Grid.grid n d.delta).add_mem (hgrid hx.2) hc
    let x' : Grid.grid n d.delta := ⟨x, hxg⟩
    have hclass : Grid.classOf B d.delta x' = Grid.classOf B d.delta g :=
      (Grid.classOf_eq_iff B d.delta x' g).mpr hx.2
    refine (p.expect_congr ?_).trans (leafUniformLaw_mass B hB hδ hgrid
      (fundamentalCell_coordinate_bound B hB hRadius) m (by omega) halign g x' hx.1 hclass)
    intro w _
    have he : round w = some x ↔ leafRoundedProposal B hB d.delta R hgrid g w.val = some x' := by
      change (leafRoundedProposal B hB d.delta R hgrid g w.val).map Subtype.val =
        (some x').map Subtype.val ↔ _
      exact (Option.map_injective Subtype.val_injective).eq_iff
    simp only [he]
  simp only [MomentsAt, idealBuild, radiusAt, Nat.sub_zero, factorAt, ENNReal.ofReal_one, one_mul]
  rw [hLaw]
  refine ⟨?_, ?_, ?_⟩
  · intro xs hxs x hx
    obtain ⟨K, hK, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hxs
    have h := idealLeaf_supported p coin round valid (fun w _ => hlegal w) M K
      ((FiniteLaw.mem_support L K).mpr hK)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
    exact h i
  · intro x hx
    rw [firstMoment_output L x]
    exact congrArg ENNReal.ofReal (idealLeaf_moments p round hN hV hBox x x
      (hmass x hx) (hmass x hx)).1
  · intro x y hx hy
    have hA : 0 ≤ (N n : ℝ) * covolume B / (2 * (R : ℝ)) ^ n :=
      div_nonneg (mul_nonneg hN.le (covolume_nonneg B)) hBox.le
    rw [factorialMoment_output L x y, ← ENNReal.ofReal_pow hA]
    exact ENNReal.ofReal_le_ofReal (idealLeaf_moments p round hN hV hBox x y
      (hmass x hx) (hmass y hy)).2.2

end LinftySVP.Layered.Main
