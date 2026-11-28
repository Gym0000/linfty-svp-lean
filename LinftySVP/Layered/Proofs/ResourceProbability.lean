import LinftySVP.Layered.Proofs.StopProbability
import LinftySVP.Layered.Proofs.MergeMoments
import LinftySVP.Layered.Proofs.ExtractionLoss

/-! Expected costs and interruption probabilities on the same rooted tree law. -/

noncomputable section

namespace LinftySVP.Layered.Main.ResourceProbability
open Algorithm Model LossProbability StopProbability Moments
open scoped Classical ENNReal BigOperators

open private ok_map_apply from LinftySVP.Layered.Proofs.ExtractionLoss

def mean {α : Type} (p : PMF α) (f : α → ℝ≥0∞) := ∑' a, p a * f a

theorem mean_mono {α : Type} (p : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a ≤ g a) : mean p f ≤ mean p g := by
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) (zero_le)
  · rw [(p.apply_eq_zero_iff a).mpr ha, zero_mul, zero_mul]

theorem mean_congr {α : Type} (p : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a = g a) : mean p f = mean p g :=
  le_antisymm (mean_mono p fun a ha => (h a ha).le) (mean_mono p fun a ha => (h a ha).ge)

@[simp] theorem mean_const {α : Type} (p : PMF α) (x : ℝ≥0∞) : mean p (fun _ => x) = x := by
  rw [mean, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem mean_add {α : Type} (p : PMF α) (f g : α → ℝ≥0∞) :
    mean p (fun a => f a + g a) = mean p f + mean p g := by
  simp only [mean, mul_add, ENNReal.tsum_add]

theorem mean_bind {α β : Type} (p : PMF α) (q : α → PMF β) (f : β → ℝ≥0∞) :
    mean (p.bind q) f = mean p (fun a => mean (q a) f) := by
  simp only [mean, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem mean_map {α β : Type} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    mean (p.map g) f = mean p (fun a => f (g a)) := by
  change mean (p.bind (fun a => PMF.pure (g a))) f = _
  rw [mean_bind]
  congr 1
  funext a
  rw [mean, tsum_eq_single (g a)]
  · simp [PMF.pure_apply]
  · intro b h
    simp [PMF.pure_apply, h, Ne.symm h]

theorem measure_eq_mean {α : Type} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E = mean p (fun a => if a ∈ E then 1 else 0) := by
  rw [mean, PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ E <;> simp [Set.indicator_apply, ha]

theorem measure_of_support {α : Type} (p : PMF α) (E : Set α)
    (h : ∀ a ∈ p.support, a ∈ E) : p.toOuterMeasure E = 1 :=
  (p.toOuterMeasure_apply_eq_one_iff E).mpr h

def risk {α : Type} (c : Comp (Answer α)) (e : Stop) :=
  c.value.toOuterMeasure (errorEvent α e)

theorem risk_eq_zero {α : Type} {c : Comp (Answer α)} {e : Stop} (h : avoids c e) : risk c e = 0 :=
  measure_eq_zero (fun x hx hx' => h ((Set.mem_singleton_iff.mp hx') ▸ hx))

@[simp] theorem risk_pay {α : Type} (c : Comp (Answer α)) (fee : ℕ) (e : Stop) :
    risk (Comp.pay fee c) e = risk c e := by simp only [risk, Comp.value_pay]

theorem stop_branch_le {α β : Type} (c : Comp (Answer α)) (p : PMF α)
    (f : Answer α → Comp β) (E : Set β) (e : Stop) (g : α → ℝ≥0∞)
    (hc : ∀ x, c.value (.ok x) ≤ p x)
    (herr : ∀ i, (f (.error i)).value.toOuterMeasure E ≤ if i = e then 1 else 0)
    (hok : ∀ x, .ok x ∈ c.value.support → (f (.ok x)).value.toOuterMeasure E ≤ g x) :
    (c.bind f).value.toOuterMeasure E ≤ risk c e + mean p g := by
  rw [Comp.value_bind, PMF.toOuterMeasure_bind_apply, risk, PMF.toOuterMeasure_apply]
  have hmap : mean (p.map (@Except.ok Stop α)) (fun x => match x with
      | .error _ => 0
      | .ok x => g x) = mean p g := mean_map _ _ _
  rw [← hmap, mean, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  rintro (i | x)
  · simp only [mul_zero, add_zero, Set.indicator_apply, errorEvent, Set.mem_singleton_iff,
      Except.error.injEq]
    by_cases hi : i = e
    · simp only [hi, ite_true]
      exact (mul_le_mul_of_nonneg_left (by simpa only [hi, ite_true] using herr i) zero_le).trans_eq (mul_one _)
    · simp only [hi, ite_false]
      have hz : (f (.error i)).value.toOuterMeasure E = 0 :=
        le_zero_iff.mp (by simpa only [hi, ite_false] using herr i)
      rw [hz, mul_zero]
  · simp only [errorEvent, Set.indicator_apply, Set.mem_singleton_iff, reduceCtorEq, ite_false, zero_add]
    rw [ok_map_apply]
    by_cases hx : .ok x ∈ c.value.support
    · exact mul_le_mul' (hc x) (hok x hx)
    · rw [(c.value.apply_eq_zero_iff _).mpr hx, zero_mul]
      positivity

theorem andThen_le {α β : Type} (c : Comp (Answer α)) (p : PMF α)
    (f : α → Comp (Answer β)) (e : Stop) (g : α → ℝ≥0∞)
    (hc : ∀ x, c.value (.ok x) ≤ p x)
    (hf : ∀ x, .ok x ∈ c.value.support → risk (f x) e ≤ g x) :
    risk (andThen c f) e ≤ risk c e + mean p g := by
  unfold andThen
  refine stop_branch_le c p _ (errorEvent β e) e g hc ?_ hf
  intro i
  simp [errorEvent, PMF.toOuterMeasure_pure_apply]

theorem shift_atom {n : ℕ} (d : GridData n) (S : ℕ) (z : Vec n) :
    (shift S d).value (.ok z) ≤ idealShift d z := by
  have h := shift_event_le d S {z}
  have he : okEvent ({z} : Set (Vec n)) = {.ok z} := by ext o; cases o <;> simp
  rwa [he, PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h

theorem markov {α : Type} (p : PMF α) (f : α → ℕ) (C : ℕ) (hC : 0 < C) :
    p.toOuterMeasure {x | C < f x} ≤ mean p (fun x => (f x : ℝ≥0∞)) * (C : ℝ≥0∞)⁻¹ := by
  have he : mean p (fun x => (f x : ℝ≥0∞)) * (C : ℝ≥0∞)⁻¹ =
      mean p (fun x => (f x : ℝ≥0∞) * (C : ℝ≥0∞)⁻¹) := by
    unfold mean
    rw [← ENNReal.tsum_mul_right]
    simp only [mul_assoc]
  rw [measure_eq_mean, he]
  apply mean_mono
  intro x _
  split
  · have hx : (C : ℝ≥0∞) ≤ f x := by
      exact_mod_cast (show C ≤ f x from (show C < f x by assumption).le)
    rw [← ENNReal.mul_inv_cancel (show (C : ℝ≥0∞) ≠ 0 by exact_mod_cast hC.ne') (by simp)]
    exact mul_le_mul_of_nonneg_right hx (zero_le)
  · positivity

open private gridPoint gridPoint_val reduce_mem_grid reduce_class shift_classes
  diff_reduce_mem reduceCoset_eq_of_sub_mem representative class_representative bind_congr_support
  idealShift_grid idealBuild_congr_coset gridChildren gridChildren_projected gridChildren_moments
  radius_aligned radius_pos from LinftySVP.Layered.Proofs.MergeMoments

abbrev Coset {n : ℕ} (d : GridData n) := Grid.GridQuotient d.gamma.basis d.delta

private def canon {n : ℕ} (d : GridData n) (c : Coset d) : Vec n :=
  reduceCoset d.gamma.basis (representative d c).val

theorem shift_uniform {n : ℕ} (d : GridData n) (hd : Admissible d) [Fintype (Coset d)] :
    idealShift d = (Grid.uniformPMF (Coset d)).map (canon d) := by
  have h := shift_classes d hd quotientUniform_holds
  rw [← h, PMF.map_comp]
  conv_lhs => rw [← PMF.map_id (idealShift d)]
  unfold PMF.map
  apply bind_congr_support
  intro a ha
  apply congrArg PMF.pure
  let c := Grid.classOf d.gamma.basis d.delta (gridPoint d.delta a)
  have horig : a = reduceCoset d.gamma.basis a := by
    obtain ⟨x, _, h⟩ := (PMF.mem_support_map_iff ..).mp ha
    have hdiff := diff_reduce_mem d.gamma.basis
      (fun i => d.delta * digit (period d) x i.val)
    exact h ▸ reduceCoset_eq_of_sub_mem _ hd.2.2.1 hdiff
  have hclass := (Grid.classOf_eq_iff ..).mp (class_representative d c)
  change a = reduceCoset d.gamma.basis (representative d c).val
  refine horig.trans (reduceCoset_eq_of_sub_mem d.gamma.basis hd.2.2.1 ?_)
  have hdiff := (latticeSubgroup d.gamma.basis).neg_mem hclass
  change a - (representative d c).val ∈ latticeSubgroup d.gamma.basis
  simpa only [neg_sub, gridPoint_val (idealShift_grid d hd.2.2.2.1 ha)] using hdiff

private theorem shifted_canon {n : ℕ} (d : GridData n) (hd : Admissible d)
    (a : Coset d) (c : Grid.grid n d.delta) :
    reduceCoset d.gamma.basis (canon d a-c.val) =
      canon d (a - Grid.classOf d.gamma.basis d.delta c) := by
  let A := d.gamma.basis
  let x := gridPoint d.delta (canon d a)
  have hx : x.val = canon d a := gridPoint_val (reduce_mem_grid hd.2.2.2.1 (representative d a))
  have hxclass : Grid.classOf A d.delta x = a :=
    (reduce_class hd.2.2.2.1 (representative d a)).trans (class_representative d a)
  have hc : Grid.classOf A d.delta (x-c) = a - Grid.classOf A d.delta c := by
    rw [map_sub, hxclass]
  have hlat := (Grid.classOf_eq_iff ..).mp (hc.trans (class_representative d _).symm)
  change x.val-c.val - (representative d _).val ∈ lattice A at hlat
  rw [hx] at hlat
  exact reduceCoset_eq_of_sub_mem _ hd.2.2.1 hlat

theorem mean_shift_sub {n : ℕ} (d : GridData n) (hd : Admissible d) (c : Vec n)
    (hc : c ∈ Grid.grid n d.delta) (f : Vec n → ℝ≥0∞) :
    mean (idealShift d) (fun a => f (reduceCoset d.gamma.basis (a-c))) = mean (idealShift d) f := by
  letI : Finite (Coset d) := Grid.finite_gridQuotient _ hd.2.2.1 _ hd.2.1 hd.2.2.2.1
  letI : Fintype (Coset d) := Fintype.ofFinite _
  let e : Coset d ≃ Coset d := Equiv.subRight (Grid.classOf d.gamma.basis d.delta ⟨c,hc⟩)
  rw [shift_uniform d hd, mean_map, mean_map]
  simp_rw [shifted_canon d hd _ ⟨c,hc⟩]
  change mean (Grid.uniformPMF (Coset d)) (fun a => f (canon d (e a))) = _
  rw [← mean_map _ e (fun a => f (canon d a))]
  simp only [Grid.uniformPMF_map_equiv]

private theorem build_step (a : Input) (d : GridData a.n) (hd : Admissible d)
    (tc : TreeComparison) (k : ℕ) (hk : k+1 ≤ treeDepth a.n)
    (c : Vec a.n) (hc : c ∈ Grid.grid a.n d.delta)
    (e : Stop) (he : e ≠ .random) (localBound : Vec a.n → List (Vec a.n) → List (Vec a.n) → ℝ≥0∞)
    (hLocal : ∀ z ∈ (idealShift d).support, ∀ xs ys,
      risk (merge a.S d (treeDepth a.n-(k+1)) xs ys) e ≤ localBound z xs ys) :
    risk (build a.S d (k+1) c) e ≤
      2 * mean (idealShift d) (fun z => risk (build a.S d k z) e) +
      mean (idealShift d) (fun z =>
        mean (idealBuild d k z) (fun xs =>
          mean (idealBuild d k (reduceCoset d.gamma.basis (z-c))) (localBound z xs))) := by
  let L := fun z => risk (build a.S d k z) e
  let M := fun z => mean (idealBuild d k z) (fun xs =>
    mean (idealBuild d k (reduceCoset d.gamma.basis (z-c))) (localBound z xs))
  rw [build, risk_pay]
  calc
    _ ≤ risk (shift a.S d) e +
        mean (idealShift d) (fun z => L z + (L (reduceCoset d.gamma.basis (z-c)) + M z)) := by
      refine andThen_le _ (idealShift d) _ e _ (shift_atom d a.S) ?_
      intro z hz
      have hz' : z ∈ (idealShift d).support := by
        rw [PMF.mem_support_iff] at hz ⊢
        exact ne_of_gt ((pos_iff_ne_zero.mpr hz).trans_le (shift_atom d a.S z))
      have hg : z ∈ Grid.grid a.n d.delta := idealShift_grid d hd.2.2.2.1 hz'
      let y := reduceCoset d.gamma.basis (z-c)
      have hy : y ∈ Grid.grid a.n d.delta :=
        reduce_mem_grid hd.2.2.2.1 ⟨z-c, (Grid.grid a.n d.delta).sub_mem hg hc⟩
      have hRight (xs : List (Vec a.n)) :
          risk (andThen (build a.S d k y) (merge a.S d (treeDepth a.n-(k+1)) xs)) e ≤
            L y + mean (idealBuild d k y) (localBound z xs) :=
        andThen_le _ _ _ _ _ (tc a d hd k (by omega) y hy) (fun ys _ => hLocal z hz' xs ys)
      refine (andThen_le _ _ _ _ _ (tc a d hd k (by omega) z hg) (fun xs _ => hRight xs)).trans ?_
      rw [mean_add, mean_const]
    _ = _ := by
      rw [risk_eq_zero (shift_avoids _ _ he), zero_add, mean_add, mean_add,
        mean_shift_sub d hd c hc L, two_mul, add_assoc]

theorem build_average {a : Input} {d : GridData a.n} (hd : Admissible d) (tc : TreeComparison)
    (e : Stop) (he : e ≠ .random) (M : ℝ≥0∞)
    (hLeaf : ∀ z, risk (leaf a.S d z) e = 0)
    (localBound : ℕ → Vec a.n → List (Vec a.n) → List (Vec a.n) → ℝ≥0∞)
    (hLocal : ∀ k, k+1 ≤ treeDepth a.n → ∀ z ∈ (idealShift d).support, ∀ xs ys,
      risk (merge a.S d (treeDepth a.n-(k+1)) xs ys) e ≤ localBound k z xs ys)
    (hMean : ∀ k, k+1 ≤ treeDepth a.n →
      mean (idealShift d) (fun c => mean (idealShift d) (fun z =>
        mean (idealBuild d k z) (fun xs =>
          mean (idealBuild d k (reduceCoset d.gamma.basis (z-c))) (localBound k z xs)))) ≤ M)
    (k : ℕ) (hk : k ≤ treeDepth a.n) :
    mean (idealShift d) (fun z => risk (build a.S d k z) e) ≤
      ↑(2^k-1 : ℕ) * M := by
  induction k with
  | zero =>
    simp only [build, risk_pay, hLeaf, mean_const, pow_zero, Nat.sub_self, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    let L := mean (idealShift d) (fun z => risk (build a.S d k z) e)
    calc
      _ ≤ mean (idealShift d) (fun c => 2*L + mean (idealShift d) (fun z =>
          mean (idealBuild d k z) (fun xs =>
            mean (idealBuild d k (reduceCoset d.gamma.basis (z-c))) (localBound k z xs)))) := by
        apply mean_mono
        intro c hc
        exact build_step a d hd tc k hk c (idealShift_grid d hd.2.2.2.1 hc) e he _ (hLocal k hk)
      _ ≤ 2*(↑(2^k-1 : ℕ)*M) + M := by
        rw [mean_add, mean_const]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (zero_le)) (hMean k hk)
      _ = _ := by
        have hp : 2^(k+1)-1 = 2*(2^k-1)+1 := by
          rw [pow_succ]
          have := Nat.two_pow_pos k
          omega
        rw [hp]
        push_cast
        ring

end LinftySVP.Layered.Main.ResourceProbability
