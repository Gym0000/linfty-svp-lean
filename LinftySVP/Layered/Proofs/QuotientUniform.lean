import LinftySVP.Layered.Main.Obligations

/-! Uniform law of the periodic grid sampler on the actual grid quotient. -/

noncomputable section

namespace LinftySVP.Layered.Main

open Algorithm Model
open scoped Classical ENNReal

theorem idealIndex_eq_map_fin {m : ℕ} (hm : 0 < m) :
    idealIndex m =
      (@Grid.uniformPMF (Fin m) _ ⟨⟨0, hm⟩⟩).map Fin.val := by
  cases m with
  | zero => omega
  | succ m => rfl

private theorem fold_den (qs : List ℚ) (a : ℕ) (ha : 0 < a) :
    let m := qs.foldl (fun b q => b.lcm q.den) a
    0 < m ∧ a ∣ m ∧ ∀ q ∈ qs, q.den ∣ m := by
  induction qs generalizing a with
  | nil => simp [ha]
  | cons q qs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨hp, hd, hqs⟩ := ih (a.lcm q.den) (Nat.lcm_pos ha q.den_pos)
    refine ⟨hp, (Nat.dvd_lcm_left _ _).trans hd, ?_⟩
    rintro r (rfl | hr)
    · exact (Nat.dvd_lcm_right _ _).trans hd
    · exact hqs r hr

private theorem period_pos {n : ℕ} (d : GridData n) : 0 < period d :=
  (fold_den _ 1 Nat.one_pos).1

private theorem period_clears_entry {n : ℕ} (d : GridData n) (i j : Fin n) :
    ∃ z : ℤ, rationalInverse d.gamma.basis i j * d.delta * (period d : ℚ) = z := by
  let A := rationalInverse d.gamma.basis
  let q := A i j * d.delta
  have hmem : q ∈ (entries A).map (· * d.delta) := by
    apply List.mem_map.mpr
    refine ⟨A i j, List.mem_flatten.mpr ⟨List.ofFn (A i), ?_, ?_⟩, rfl⟩
    · exact List.mem_ofFn.mpr ⟨i, rfl⟩
    · exact List.mem_ofFn.mpr ⟨j, rfl⟩
  obtain ⟨k, hk⟩ : q.den ∣ period d := (fold_den _ 1 Nat.one_pos).2.2 q hmem
  refine ⟨q.num * (k : ℤ), ?_⟩
  change q * (period d : ℚ) = _
  rw [hk, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

private def scaledGrid (n : ℕ) (δ : ℚ) : (Fin n → ℤ) →+ Grid.grid n δ where
  toFun k := ⟨fun i => δ * k i, fun i => ⟨k i, rfl⟩⟩
  map_zero' := by ext i; simp
  map_add' k l := by
    apply Subtype.ext
    funext i
    change δ * ((k i + l i : ℤ) : ℚ) = δ * k i + δ * l i
    rw [Int.cast_add, mul_add]

private theorem period_mul_mem_lattice {n : ℕ} (d : GridData n) (hB : d.gamma.basis.det ≠ 0)
    (k : Fin n → ℤ) :
    (scaledGrid n d.delta (fun i => (period d : ℤ) * k i) : Vec n) ∈ lattice d.gamma.basis := by
  let B := d.gamma.basis
  let x : Vec n := fun i => d.delta * ((period d : ℤ) * k i : ℤ)
  choose C hC using period_clears_entry d
  let z : Fin n → ℤ := fun i => ∑ j, C i j * k j
  have hz : (fun i => (z i : ℚ)) = (rationalInverse B).mulVec x := by
    funext i
    simp only [z, Matrix.mulVec, dotProduct, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_mul, ← hC i j]
    simp only [x, B, Int.cast_mul, Int.cast_natCast, mul_assoc]
  refine ⟨z, ?_⟩
  change B.mulVec (fun i => (z i : ℚ)) = x
  rw [hz, rationalInverse_eq, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]

private theorem class_eq_of_cast_eq {n : ℕ} (d : GridData n) (hB : d.gamma.basis.det ≠ 0)
    {k l : Fin n → ℤ} (h : ∀ i, (k i : ZMod (period d)) = l i) :
    Grid.classOf d.gamma.basis d.delta (scaledGrid n d.delta k) =
      Grid.classOf d.gamma.basis d.delta (scaledGrid n d.delta l) := by
  have hd (i : Fin n) : (period d : ℤ) ∣ k i - l i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, h i, sub_self]
  choose a ha using hd
  apply (Grid.classOf_eq_iff _ _ _ _).mpr
  have he : k - l = (fun i => (period d : ℤ) * a i) := funext ha
  have hp := period_mul_mem_lattice d hB a
  rw [← he, map_sub] at hp
  exact hp

private def residueClass {n : ℕ} (d : GridData n) (hB : d.gamma.basis.det ≠ 0)
    [NeZero (period d)] :
    (Fin n → ZMod (period d)) →+ Grid.GridQuotient d.gamma.basis d.delta where
  toFun x := Grid.classOf d.gamma.basis d.delta (scaledGrid n d.delta (fun i => (x i).val))
  map_zero' := by
    change Grid.classOf _ _ (scaledGrid n d.delta (fun i => ((0 : ZMod (period d)).val : ℤ))) = 0
    simp only [ZMod.val_zero, Nat.cast_zero, ← Pi.zero_def, map_zero]
  map_add' x y := by
    change Grid.classOf _ _ (scaledGrid n d.delta (fun i => ((x i + y i).val : ℤ))) =
      Grid.classOf _ _ (scaledGrid n d.delta (fun i => ((x i).val : ℤ))) +
        Grid.classOf _ _ (scaledGrid n d.delta (fun i => ((y i).val : ℤ)))
    rw [← map_add, ← map_add]
    apply class_eq_of_cast_eq d hB
    intro i
    simp only [Int.cast_natCast, Pi.add_apply, Int.cast_add, ZMod.natCast_zmod_val]

private theorem residueClass_surjective {n : ℕ} (d : GridData n)
    (hB : d.gamma.basis.det ≠ 0) [NeZero (period d)] :
    Function.Surjective (residueClass d hB) := by
  intro a
  obtain ⟨v, rfl⟩ := Grid.classOf_surjective d.gamma.basis d.delta a
  obtain ⟨k, hk⟩ := Grid.mem_grid_iff.mp v.property
  have hv : scaledGrid n d.delta k = v := Subtype.ext (funext hk)
  refine ⟨fun i => (k i : ZMod (period d)), ?_⟩
  rw [← hv]
  apply class_eq_of_cast_eq d hB
  intro i
  simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (k i : ZMod (period d))

private theorem uniformPMF_map_surjective {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f) :
    (Grid.uniformPMF G).map f = Grid.uniformPMF H := by
  classical
  let p := (Grid.uniformPMF G).map f
  have hmass (a b : H) : p a = p b := by
    have hfiber (c : H) : p c =
        ((Finset.univ.filter fun g => f g = c).card : ℝ≥0∞) *
          (Fintype.card G : ℝ≥0∞)⁻¹ := by
      change ((Grid.uniformPMF G).map f) c = _
      rw [PMF.map_apply, tsum_fintype]
      simp only [Grid.uniformPMF_apply, eq_comm (a := c)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hfiber a, hfiber b, AddMonoidHom.card_fiber_eq_of_mem_range f (hf a) (hf b)]
  apply PMF.ext
  intro a
  have hsum := p.tsum_coe
  rw [tsum_fintype] at hsum
  simp_rw [fun b => hmass b a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard := ENNReal.mul_inv_cancel
    (a := (Fintype.card H : ℝ≥0∞)) (by exact_mod_cast Fintype.card_ne_zero) (by simp)
  change p a = (Fintype.card H : ℝ≥0∞)⁻¹
  calc
    p a = 1 * p a := (one_mul _).symm
    _ = ((Fintype.card H : ℝ≥0∞)⁻¹ * Fintype.card H) * p a := by
      rw [mul_comm ((Fintype.card H : ℝ≥0∞)⁻¹) (Fintype.card H : ℝ≥0∞), hcard]
    _ = (Fintype.card H : ℝ≥0∞)⁻¹ := by rw [mul_assoc, hsum, mul_one]

private theorem reduced_sub_mem_iff {n : ℕ} (B : RationalBasis n) (x v : Vec n) :
    reduceCoset B x - v ∈ lattice B ↔ x - v ∈ lattice B := by
  let t := B.mulVec (fun i => (⌊(rationalInverse B).mulVec x i⌋ : ℤ))
  have ht : t ∈ latticeSubgroup B := ⟨_, rfl⟩
  change x - t - v ∈ latticeSubgroup B ↔ x - v ∈ latticeSubgroup B
  rw [sub_right_comm]
  constructor
  · intro h
    simpa only [sub_add_cancel] using (latticeSubgroup B).add_mem h ht
  · exact fun h => (latticeSubgroup B).sub_mem h ht

private theorem val_finEquiv {m : ℕ} [NeZero m] (x : Fin m) :
    ((ZMod.finEquiv m) x).val = x.val := by
  cases m with
  | zero => exact x.elim0
  | succ m => rfl

theorem quotientUniform_holds : GridUniform := by
  intro n d hd v hv
  obtain ⟨_, hδ, hB, hgrid, _⟩ := hd
  let _ : NeZero (period d) := ⟨(period_pos d).ne'⟩
  let := Grid.finite_gridQuotient d.gamma.basis hB d.delta hδ hgrid
  let := Fintype.ofFinite (Grid.GridQuotient d.gamma.basis d.delta)
  let e : Fin (period d ^ n) ≃ (Fin n → ZMod (period d)) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv _).toEquiv)
  let f := residueClass d hB
  let c := Grid.classOf d.gamma.basis d.delta ⟨v, hv⟩
  let sample (a : ℕ) := reduceCoset d.gamma.basis (fun i => d.delta * digit (period d) a i.val)
  have he (a : Fin (period d ^ n)) (i : Fin n) :
      (e a i).val = digit (period d) a.val i.val := by
    change ((ZMod.finEquiv _) (finFunctionFinEquiv.symm a i)).val = _
    rw [val_finEquiv]
    rfl
  have hpre : (sample ∘ (Fin.val : Fin (period d ^ n) → ℕ)) ⁻¹'
      {z | z - v ∈ lattice d.gamma.basis} = (f ∘ e) ⁻¹' {c} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Function.comp_apply,
      sample, reduced_sub_mem_iff]
    change _ ↔ Grid.classOf _ _ (scaledGrid n d.delta (fun i => ((e a i).val : ℤ))) = c
    rw [Grid.classOf_eq_iff]
    simp only [scaledGrid, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_natCast, he]
  change ((idealIndex (period d ^ n)).map sample).toOuterMeasure _ = _
  rw [idealIndex_eq_map_fin (pow_pos (period_pos d) _), PMF.map_comp]
  rw [PMF.toOuterMeasure_map_apply, hpre,
    ← PMF.toOuterMeasure_map_apply, ← PMF.map_comp, Grid.uniformPMF_map_equiv,
    uniformPMF_map_surjective f (residueClass_surjective d hB),
    PMF.toOuterMeasure_apply_singleton, Grid.uniformPMF_apply, Nat.card_eq_fintype_card]

end LinftySVP.Layered.Main
