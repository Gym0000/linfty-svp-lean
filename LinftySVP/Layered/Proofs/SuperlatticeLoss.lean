import LinftySVP.Layered.Proofs.LossProbability
import LinftySVP.Layered.Proofs.Gamma
import LinftySVP.Implementation.NonzeroVectorRuntime

/-! Bad superlattice draws and the basis check on the chosen-scale visit. -/

noncomputable section
namespace LinftySVP.Layered.Main

open Algorithm Model LossProbability
open Superlattice (sampleLift)
open Superlattice.GoodEvent Superlattice.ForcedTerm
open scoped Classical ENNReal BigOperators

namespace SuperlatticeLoss

theorem chosenScale_one (B : RationalBasis 1) (hb : ValidInput B) :
    (chosenScale B hb : ℝ) = shortestLength B := by
  have hlow : scaleLower B = |B 0 0| := by
    have hInv : rationalInverse B 0 0 = (B 0 0)⁻¹ := by
      simp [rationalInverse, Matrix.adjugate_fin_one]
    have hi : (inverseRowBound B : ℚ) = |(B 0 0)⁻¹| := by
      have hsingle : (Finset.univ : Finset (Fin 1)) = {0} := by
        ext j
        simp [Subsingleton.elim _ _]
      let row : Fin 1 → ℚ≥0 := fun i => ∑ j : Fin 1,
        (⟨|rationalInverse B i j|, abs_nonneg _⟩ : ℚ≥0)
      change ((Finset.univ.sup row : ℚ≥0) : ℚ) = _
      rw [hsingle, Finset.sup_singleton]
      have hr : row 0 = ⟨|rationalInverse B 0 0|, abs_nonneg _⟩ :=
        Fin.sum_univ_one _
      rw [hr]
      exact congrArg abs hInv
    rw [scaleLower, hi, abs_inv, inv_inv]
  have hcol : infNorm (column B hb 0).val ≤ (|B 0 0| : ℚ) := by
    apply (infNorm_le_iff (by positivity)).mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [column, Rat.cast_abs]
  have hl : shortestLength B ≤ (scaleLower B : ℝ) := by
    rw [hlow]
    exact (shortestLength_le_infNorm (column B hb 0).property.1
      (column B hb 0).property.2).trans hcol
  have he := chosenScale_spec B hb
  apply le_antisymm he.2.1 (hl.trans _)
  obtain ⟨j, _, hj⟩ := List.mem_map.mp he.1
  rw [← hj]
  exact_mod_cast le_mul_of_one_le_right (scaleLower_pos B hb.1 hb.2).le
    (one_le_pow₀ (le_add_of_nonneg_right (by unfold rationalEta; positivity)))

theorem width_mem_ge {n : ℕ} {ell r : ℚ} (he : 0 < ell)
    (hr : r ∈ ell :: widths n ell) : (ell : ℝ) ≤ (r : ℝ) := by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact le_rfl
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
  rw [rationalWidth_eq, width]
  exact le_mul_of_one_le_left (by exact_mod_cast he.le) (widthRatio_at_least_one _ _)

theorem good_theta {n : ℕ} (L6 : Literature.BoxPeriodization) {B A : RationalBasis n}
    {g : Gamma n} {ell r : ℚ} (hA : A.det ≠ 0) (hell : 0 < ell)
    (hspan : latticeSubgroup A = Superlattice.superlattice B g.p
      (sampleLift (fun i => (g.u i : ZMod g.p))))
    (hg : ¬badGamma B ell g) (hr : r ∈ ell :: widths n ell) :
    Analysis.theta A r ≤ 1 / (2 : ℝ) ^ h n := by
  have hrpos := (show 0 < (ell : ℝ) by exact_mod_cast hell).trans_le (width_mem_ge hell hr)
  rw [Geometry.sampled_basis_theta L6 B A hA g.p _ hrpos hspan, one_div, ← zpow_natCast,
    ← zpow_neg]
  exact le_of_not_gt (fun hbad => hg ⟨r, hr, hbad⟩)

theorem prime_at_range {a : Input} {ell : ℚ} {p : ℕ} (hp : PrimeAt a ell p) :
    primeSearchLower a.B ell ≤ p ∧ p ≤ 2 * primeSearchLower a.B ell :=
  primeLoop_range _ _ _ _ _ _ hp

theorem prime_at_lower {a : Input} {ell : ℚ} {p : ℕ} (hp : PrimeAt a ell p) :
    (9 / 8 : ℝ) ^ a.n * covolume a.B / (ell : ℝ) ^ a.n * 2 ^ (4 * h a.n) ≤ p := by
  rw [← primeTarget_real]
  exact_mod_cast (primeTarget_le_searchLower a.B ell).trans (by exact_mod_cast (prime_at_range hp).1)

theorem gamma_sample {n p : ℕ} {B : RationalBasis n} {g : Gamma n}
    (hp : p.Prime) (hn : 1 ≤ n) (hg : Except.ok g ∈ (gamma B p).value.support) :
    g.p = p ∧ (∃ u : GFH26a.V n p, u ≠ 0 ∧
      u = (fun i => (g.u i : ZMod p)) ∧ sampleLift u = fun i => (g.u i : ℤ)) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x, hx, hval⟩ := andThen_ok hg
  let i : Fin (p ^ n - 1) := ⟨x, uniform_lt hx⟩
  have he : g.u = fun j => digit p (x + 1) j.val := by
    simp only [costed_value, PMF.mem_support_pure_iff, Except.ok.injEq] at hval
    exact (congrArg Gamma.u hval)
  let u := Implementation.nonzeroVectorEquiv n p i
  refine ⟨gamma_prime_tag hg, u.val, u.property, ?_, ?_⟩
  · funext j
    exact (Implementation.NonzeroVectorRuntime.nonzeroVector_coordinate i j).trans
      (congrArg (fun w : Fin n → ℕ => (w j : ZMod p)) he).symm
  · funext j
    change ((u.val j).val : ℤ) = _
    rw [Implementation.NonzeroVectorRuntime.nonzeroVector_coordinate i j]
    change (((digit p (x+1) j.val : ℕ) : ZMod p).val : ℤ) = _
    rw [← congrFun he j, ZMod.val_natCast_of_lt (gamma_digits hp.pos hg j)]

theorem fine_theta_le (L4 : Literature.CubeMinkowski) (L6 : Literature.BoxPeriodization)
    {n p : ℕ} (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    {ell R : ℝ} (hell : 0 < ell) (hscale : ell ≤ shortestLength B)
    (hp : 0 < p) (hprime : (9 / 8 : ℝ) ^ n * covolume B / ell ^ n * 2 ^ (4 * h n) ≤ p)
    (hR : ell / 4 ≤ R) :
    Analysis.theta B ((p : ℝ) * R) ≤ 1 / (2 : ℝ) ^ (4 * h n) := by
  let H : ℝ := 2 ^ h n
  have hH : 0 < H := by dsimp [H]; positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRpos : 0 < R := by linarith
  have hQ : (4 : ℝ) ≤ Q n := by exact_mod_cast Q_ge_four n
  have hparam : (Q n : ℝ) * ((n : ℝ) + 2) ^ 10 ≤ H := by
    dsimp [H]
    exact_mod_cast parameter_le_two_pow_h n
  have hHge : 8 * (n : ℝ) ^ 5 ≤ H := by
    calc
      _ ≤ 4 * ((n : ℝ) + 2) ^ 10 := by
        rw [show (10 : ℕ) = 5 + 5 by decide, pow_add]
        have ha : (2 : ℝ) ≤ ((n : ℝ) + 2) ^ 5 :=
          (by norm_num : (2 : ℝ) ≤ 2 ^ 5).trans (by gcongr; linarith)
        have hb : (n : ℝ) ^ 5 ≤ ((n : ℝ) + 2) ^ 5 := by gcongr; linarith
        nlinarith [mul_le_mul ha hb (by positivity) (by positivity : (0 : ℝ) ≤ (n + 2 : ℝ) ^ 5)]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hQ (by positivity)).trans hparam
  have hH8 : (8 : ℝ) ≤ H := by
    have hh : (1 : ℝ) ≤ (n : ℝ)^5 := one_le_pow₀ hnR
    linarith
  have hHsq : 64 * (n : ℝ)^5 ≤ H^2 := by
    convert mul_le_mul hH8 hHge (by positivity : 0 ≤ 8 * (n : ℝ)^5) hH.le using 1 <;> ring
  have hpow : (2 : ℝ) ^ (4 * h n) = H ^ 4 := by rw [mul_comm, pow_mul]
  obtain ⟨C, hC⟩ := Preprocessing.exists_geometry B hB
  let C' := (p : ℚ)⁻¹ • C
  let F := Preprocessing.columnRadius C'
  have hC' : C'.det ≠ 0 := det_inv_nat_smul_ne_zero C (hC.det_ne_zero hB) hp.ne'
  have hF : F ≤ 4 * (n : ℝ)^4 * ell / H^4 := by
    have hF0 := preprocessed_fine_radius_bound L4 B C hn hB hC hell hscale hp hprime
    rw [hpow] at hF0
    refine hF0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hred : Preprocessing.reductionFactor n ≤ 4 * (n : ℝ) := by
      unfold Preprocessing.reductionFactor
      linarith
    have h8 : (8 / 9 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc
      _ ≤ (n : ℝ)^3 * (4 * (n : ℝ)) * ell * 1 := by gcongr
      _ = _ := by ring
  have hFR : F / R ≤ 16 * (n : ℝ)^4 / H^4 := by
    apply (div_le_iff₀ hRpos).mpr
    refine hF.trans ?_
    have ht := mul_le_mul_of_nonneg_left hR
      (show 0 ≤ 16 * (n : ℝ)^4 / H^4 by positivity)
    convert ht using 1 <;> ring
  have hsmall : 4 * (n : ℝ) * (F / R) ≤ 1 / H^2 := by
    calc
      _ ≤ 4 * (n : ℝ) * (16 * (n : ℝ)^4 / H^4) := by gcongr
      _ = (64 * (n : ℝ)^5) / H^4 := by ring
      _ ≤ H^2 / H^4 := div_le_div_of_nonneg_right hHsq (by positivity)
      _ = _ := by field_simp
  have hF0 : 0 ≤ F := Preprocessing.columnRadius_nonneg _
  have hbound : 2 * (n : ℝ) * F / R ≤ 1 := by
    have hnonneg : 0 ≤ (n : ℝ)*(F/R) := by positivity
    rw [mul_div_assoc]
    nlinarith [hsmall.trans ((div_le_one (by positivity)).mpr (by nlinarith))]
  rw [← theta_fine_eq_prime_width B hB hp.ne' R]
  rw [← theta_eq_of_sameLattice L6 hC' (det_inv_nat_smul_ne_zero B hB hp.ne')
    (sameLattice_smul hC.1 _) hRpos, hpow]
  calc
    _ ≤ _ := theta_le_columnRadius L6 C' hn hC' (F := F) le_rfl hRpos hbound
    _ = (4 * (n : ℝ) * (F / R)) ^ 2 := by ring
    _ ≤ (1 / H^2)^2 := pow_le_pow_left₀ (by positivity) hsmall 2
    _ = _ := by ring

theorem parameter_pow_ge (n : ℕ) :
    (Q n : ℝ) ≤ (2 : ℝ) ^ h n ∧ (4096 : ℝ) ≤ (2 : ℝ) ^ h n := by
  have hP : (Q n : ℝ) * ((n : ℝ) + 2) ^ 10 ≤ (2 : ℝ) ^ h n := by
    exact_mod_cast parameter_le_two_pow_h n
  have h₂ : (2 : ℝ) ≤ (n : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hpow : (2 : ℝ) ^ 10 ≤ ((n : ℝ) + 2) ^ 10 := by gcongr
  have hQ : (4 : ℝ) ≤ Q n := by exact_mod_cast Q_ge_four n
  refine ⟨(le_mul_of_one_le_right (by positivity) (by linarith [show (2 : ℝ)^10 = 1024 by norm_num])).trans hP, ?_⟩
  have h := mul_le_mul hQ hpow (by positivity : (0 : ℝ) ≤ 2^10) (by positivity : (0 : ℝ) ≤ Q n)
  norm_num at h
  exact h.trans hP

private theorem sampled_mean (L4 : Literature.CubeMinkowski) (L6 : Literature.BoxPeriodization)
    (a : Input) {p : ℕ} [Fact p.Prime] (hp : PrimeAt a (chosenScale a.B a.valid) p)
    {R : ℝ} (hR : (chosenScale a.B a.valid : ℝ) ≤ R) :
    (∑ u : GFH26a.V a.n p, (if u = 0 then 0 else
      1 / ((p ^ a.n - 1 : ℕ) : ℝ)) * sampledTheta a.B p R u) ≤ 2 / (2 : ℝ) ^ (4 * h a.n) := by
  let ell := chosenScale a.B a.valid
  have he := chosenScale_spec a.B a.valid
  have hepos : 0 < (ell : ℝ) := by
    exact_mod_cast scaleGrid_positive a.B a.valid.1 a.valid.2 he.1
  have hradius : 8 * shortestLength a.B / 9 ≤ R := by
    by_cases hₙ : a.n = 1
    · obtain ⟨n, B, hb⟩ := a
      dsimp only at hₙ
      subst n
      change (chosenScale B hb : ℝ) ≤ R at hR
      have h₁ := chosenScale_one B hb
      linarith [(shortestLength_nonneg B)]
    · exact correct_scale_width hepos.le he.2.2
        (eta_le_eighth (show 2 ≤ a.n by have := a.valid.1; omega) le_rfl) hR
  have hprime := prime_at_lower hp
  apply sampledTheta_weighted_mean_le L6 a.B a.valid.1 a.valid.2
      hepos he.2.1 hradius (hepos.trans_le hR) hprime
  exact fine_theta_le L4 L6 a.B a.valid.1 a.valid.2 hepos he.2.1 (Fact.out : p.Prime).pos hprime
    (by linarith)

private theorem ideal_draw_bad_le (L4 : Literature.CubeMinkowski) (L6 : Literature.BoxPeriodization)
    (a : Input) {p : ℕ} (hprime : p.Prime) (hp : PrimeAt a (chosenScale a.B a.valid) p) :
    let ell := chosenScale a.B a.valid
    (idealIndex (p ^ a.n - 1)).toOuterMeasure
      {x | badGamma a.B ell ⟨p, (fun i => digit p (x+1) i.val), gammaBasis a.B p (fun i => digit p (x+1) i.val)⟩} ≤ 1/18 := by
  letI : Fact p.Prime := ⟨hprime⟩
  letI : NeZero p := ⟨hprime.ne_zero⟩
  let m := p ^ a.n - 1
  have hm : 0 < m := Implementation.nonzeroVector_count_pos a.valid.1 hprime.two_le
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let e := Implementation.nonzeroVectorEquiv a.n p
  let U := {u : GFH26a.V a.n p // u ≠ 0}
  letI : Nonempty U := ⟨e ⟨0, hm⟩⟩
  let ell := chosenScale a.B a.valid
  let ws := ell :: widths a.n ell
  let w : Fin ws.length → ℝ := fun i => (ws.get i : ℝ)
  let A : Set U := {u | ∃ i, 1 / (2 : ℝ) ^ h a.n ≤ sampledTheta a.B p (w i) u.val}
  let μ := Grid.uniformPMF U
  have hcard : Fintype.card U = m := (Fintype.card_congr e.symm).trans (Fintype.card_fin m)
  have hepos := scaleGrid_positive a.B a.valid.1 a.valid.2 (chosenScale_spec a.B a.valid).1
  suffices hμ : μ.toOuterMeasure A ≤ 1/18 by
    dsimp only
    rw [idealIndex_eq_map_fin hm, PMF.toOuterMeasure_map_apply]
    apply le_trans (b := (Grid.uniformPMF (Fin m)).toOuterMeasure (e ⁻¹' A))
    · apply (Grid.uniformPMF (Fin m)).toOuterMeasure.mono
      intro x hx
      obtain ⟨r, hr, hθ⟩ := hx
      change r ∈ ws at hr
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
      refine ⟨j, le_of_lt ?_⟩
      have hvec : (e x).val = fun i => (digit p (x.val+1) i.val : ZMod p) :=
        funext (Implementation.NonzeroVectorRuntime.nonzeroVector_coordinate x)
      rw [hvec, one_div, ← zpow_natCast, ← zpow_neg]
      exact hθ
    · rw [← PMF.toOuterMeasure_map_apply, Grid.uniformPMF_map_equiv e]
      exact hμ
  apply measure_le_of_toReal_le _ _ (by norm_num)
  have hbound := pmf_fixed_widths_bad_probability μ
    (fun i (u : U) => sampledTheta a.B p (w i) u.val) (h a.n)
    (fun _ _ => sampledTheta_nonneg _ _ _ _) (fun i => ?_)
  · change (μ.toOuterMeasure A).toReal ≤ _ at hbound
    apply hbound.trans
    have hcount : (Fintype.card (Fin ws.length) : ℝ) ≤ Q a.n := by
      rw [Fintype.card_fin]
      have hw : ws.length = computedDepth a.n + 2 := by simp [ws, widths, treeDepth_eq]
      rw [hw]
      exact_mod_cast (Nat.lt_two_pow_self (n := computedDepth a.n + 2)).le
    let H : ℝ := 2 ^ h a.n
    have hH : 0 < H := by dsimp [H]; positivity
    have hHpow : (2 : ℝ) ^ (3 * h a.n) = H^3 := by rw [mul_comm, pow_mul]
    have hpars := parameter_pow_ge a.n
    rw [hHpow]
    calc
      _ ≤ H * (2 / H^3) :=
        mul_le_mul_of_nonneg_right (hcount.trans hpars.1) (by positivity)
      _ = 2 / H^2 := by field_simp
      _ ≤ (2 : ℝ) / 8^2 := div_le_div_of_nonneg_left (by norm_num)
        (by norm_num) (pow_le_pow_left₀ (by norm_num) (by (dsimp [H]; linarith [hpars.2])) 2)
      _ ≤ (1/18 : ℝ≥0∞).toReal := by
        rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        norm_num
  · have hi : (ell : ℝ) ≤ w i := width_mem_ge hepos (List.get_mem ws i)
    have h := sampled_mean L4 L6 a hp hi
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : GFH26a.V a.n p)] at h
    simp only [ite_true, zero_mul, zero_add] at h
    have hw (u : U) : (μ u).toReal = 1 / (m : ℝ) := by
      rw [show μ u = (Fintype.card U : ℝ≥0∞)⁻¹ from Grid.uniformPMF_apply U u,
        hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    simp_rw [hw]
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro u _
    rw [ite_eq_right u.property]

theorem gamma_bad_le (L4 : Literature.CubeMinkowski) (L6 : Literature.BoxPeriodization)
    (a : Input) {p : ℕ} (prime : p.Prime) (hp : PrimeAt a (chosenScale a.B a.valid) p) :
    (gamma a.B p).value.toOuterMeasure (okEvent {g | badGamma a.B (chosenScale a.B a.valid) g}) ≤ 1/18 :=
  (drawn_event_le _ _ _ (Implementation.nonzeroVector_count_pos a.valid.1 prime.two_le) _ _).trans
    (ideal_draw_bad_le L4 L6 a prime hp)

private def NoBasis {α : Type} (c : Comp (Answer α)) : Prop :=
  Except.error .basis ∉ c.value.support

private theorem noBasis_costed {α : Type} {v : Answer α} (k : ℕ) (h : v ≠ .error .basis) :
    NoBasis (costed k v) := by
  simpa only [NoBasis, costed_value, PMF.mem_support_pure_iff] using Ne.symm h

private theorem noBasis_pure {α : Type} {v : Answer α} (h : v ≠ .error .basis) :
    NoBasis (Comp.pure v) := by
  simpa only [NoBasis, Comp.value_pure, PMF.mem_support_pure_iff] using Ne.symm h

private theorem noBasis_andThen {α β : Type} {c : Comp (Answer α)} {f : α → Comp (Answer β)}
    (hc : NoBasis c) (hf : ∀ a, NoBasis (f a)) : NoBasis (andThen c f) := by
  intro h
  rw [andThen, Comp.value_bind] at h
  obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).mp h
  cases a with
  | error e =>
    simp only [Comp.value_pure, PMF.mem_support_pure_iff, Except.error.injEq] at h
    exact hc (h ▸ ha)
  | ok a => exact hf a h

private theorem noBasis_pay {α : Type} {c : Comp (Answer α)} (fee : ℕ) (h : NoBasis c) :
    NoBasis (Comp.pay fee c) := by simpa only [NoBasis, Comp.value_pay] using h

private theorem noBasis_map {α β : Type} {c : Comp (Answer α)} (f : α → β) (h : NoBasis c) :
    NoBasis (mapC (fun a : Answer α => a.map f) c) := by
  intro hx
  rw [value_mapC] at hx
  obtain ⟨a, ha, hv⟩ := (PMF.mem_support_map_iff ..).mp hx
  cases a with
  | ok a => cases hv
  | error e =>
    change Except.error e = Except.error .basis at hv
    cases hv
    exact h ha

private theorem noBasis_append {α : Type} (cap : ℕ) (xs : List α) (v : α) :
    appendBelow cap xs v ≠ .error .basis := by
  unfold appendBelow guardList
  split
  · change (Except.ok (v :: xs) : Answer (List α)) ≠ .error .basis
    simp
  · change Except.error .list ≠ (.error .basis : Answer (List α))
    simp

private theorem noBasis_guard (left fee : ℕ) : guardWork left fee ≠ .error .basis := by
  rw [guardWork_def]
  split <;> simp

private theorem noBasis_bernoulli (q : ℚ) (S : ℕ) : NoBasis (bernoulli q S) :=
  noBasis_andThen (uniform_no_basis _ _) (fun _ => noBasis_costed _ (by simp))

private theorem noBasis_shift {n : ℕ} (S : ℕ) (d : GridData n) : NoBasis (shift S d) :=
  noBasis_andThen (uniform_no_basis _ _) (fun _ => noBasis_costed _ (by simp))

private theorem noBasis_root {n : ℕ} (B : RationalBasis n) (g : Gamma n) (ell : ℚ) :
    NoBasis (root B g ell) :=
  noBasis_andThen (noBasis_shift _ _) (fun _ => noBasis_costed _ (by simp))

private theorem noBasis_gamma {n : ℕ} (B : RationalBasis n) (p : ℕ) : NoBasis (gamma B p) :=
  noBasis_andThen (uniform_no_basis _ _) (fun _ => noBasis_costed _ (by simp))

private theorem noBasis_leafStep {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) (xs : List (Vec n)) :
    NoBasis (leafStep S d c xs) := by
  unfold leafStep
  apply noBasis_andThen (uniform_no_basis _ _)
  intro a
  apply noBasis_pay
  split
  · apply noBasis_andThen (noBasis_bernoulli _ _)
    intro keep
    apply noBasis_costed
    cases keep
    · simp
    · exact noBasis_append _ _ _
  · exact noBasis_pure (by simp)

private theorem noBasis_leaf {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) :
    NoBasis (leaf S d c) := by
  unfold leaf
  apply noBasis_map
  generalize ⌈proposals d⌉₊ = m
  induction m with
  | zero => exact noBasis_costed _ (by simp)
  | succ m ih => exact noBasis_andThen ih (noBasis_leafStep S d c)

private theorem noBasis_mergeScan {n : ℕ} (fee cap : ℕ) (draw : Comp (Answer Bool))
    (hd : NoBasis draw) (R r : ℚ) (ps : List (Vec n × Vec n)) (left : ℕ) (xs : List (Vec n)) :
    NoBasis (mergeScanWith fee cap draw R r ps left xs) := by
  induction ps generalizing left xs with
  | nil => exact noBasis_costed _ (by simp)
  | cons v ps ih =>
    obtain ⟨x,y⟩ := v
    rw [mergeScanWith]
    split
    · rename_i e he
      apply noBasis_costed
      intro h; cases h; exact noBasis_guard left fee he
    · apply noBasis_pay
      split
      · apply noBasis_andThen hd
        intro keep
        split
        · rename_i e he
          intro hm
          simp only [Comp.value_pure, PMF.mem_support_pure_iff, Except.error.injEq] at hm
          subst e
          cases keep
          · cases he
          · exact noBasis_append _ _ _ he
        · exact ih _ _
      · exact ih _ _

private theorem noBasis_merge {n : ℕ} (S : ℕ) (d : GridData n) (j : ℕ) (xs ys : List (Vec n)) :
    NoBasis (merge S d j xs ys) := by
  unfold merge reserved
  dsimp only
  split
  · rename_i e he
    apply noBasis_costed
    intro h; cases h; exact noBasis_guard _ _ he
  · apply noBasis_pay
    exact noBasis_mergeScan _ _ _ (noBasis_bernoulli _ _) _ _ _ _ _

private theorem noBasis_build {n : ℕ} (S : ℕ) (d : GridData n) (j : ℕ) (c : Vec n) :
    NoBasis (build S d j c) := by
  induction j generalizing c with
  | zero => exact noBasis_pay _ (noBasis_leaf S d c)
  | succ j ih =>
    rw [build]
    apply noBasis_pay
    apply noBasis_andThen (noBasis_shift _ _)
    intro z
    apply noBasis_andThen (ih z)
    intro xs
    apply noBasis_andThen (ih _)
    intro ys
    exact noBasis_merge S d _ xs ys

private theorem terminalScan_no_basis {n : ℕ} {B : RationalBasis n} (fee : ℕ)
    (ps : List (Vec n × Vec n)) (left : ℕ) (best : Candidate B)
    (out : SearchResult B) (ho : out ∈ (terminalScan fee ps left best).value.support) :
    out.stop ≠ some .basis := by
  induction ps generalizing left best out with
  | nil =>
    simp only [terminalScan, costed_value, PMF.mem_support_pure_iff] at ho
    subst out
    simp
  | cons xy ps ih =>
    obtain ⟨x,y⟩ := xy
    rw [terminalScan] at ho
    split at ho
    · rename_i e he
      simp only [costed_value, PMF.mem_support_pure_iff] at ho
      subst out
      intro h
      cases h
      exact noBasis_guard _ _ he
    · rw [Comp.value_pay] at ho
      exact ih _ _ out ho

private theorem terminalWith_no_basis {n : ℕ} {B : RationalBasis n} (fee work : ℕ)
    (d : GridData n) (z : Vec n) (xs ys : List (Vec n)) (best : Candidate B)
    (out : SearchResult B) (ho : out ∈ (terminalWith fee work d z xs ys best).value.support) :
    out.stop ≠ some .basis := by
  unfold terminalWith at ho
  dsimp only at ho
  split at ho
  · rename_i e he
    simp only [costed_value, PMF.mem_support_pure_iff] at ho
    subst out
    intro h
    cases h
    exact noBasis_guard _ _ he
  · rename_i rem hrem
    rw [Comp.value_pay, value_mapC] at ho
    obtain ⟨ret, hret, heq⟩ := (PMF.mem_support_map_iff ..).mp ho
    let L := Moments.OccurrenceList.ofList xs
    let T := Moments.OccurrenceList.ofList ys
    let labels := Search.Terminal.labelGroups L T (label B d.gamma z)
    let visit := fun (acc : Comp (SearchResult B × ℕ)) g => acc.bind fun (v,left) =>
      if v.stop.isSome then Comp.pure (v,left) else
      let l := (Search.Terminal.leftIds g).length
      let r := (Search.Terminal.rightIds g).length
      let H := Search.Terminal.threshold n
      let setup := (if l+r ≤ H then 1+l*r else 1+2^n+l+r) * fee
      match guardWork left setup with
      | .error e => costed 3 (⟨v.best,some e⟩,0)
      | .ok rem =>
        let pairs := Search.Terminal.groupReports L T (inside d.ell) H g
        let vals := pairs.map (fun ij => (L.value ij.1,T.value ij.2))
        Comp.pay setup (mapC (fun out => (out,rem - pairs.length * fee))
          (terminalScan fee vals rem v.best))
    have aux (gs : List (Search.Terminal.Group (Search.Terminal.TaggedID L T)))
        (acc : Comp (SearchResult B × ℕ))
        (hacc : ∀ a ∈ acc.value.support, a.1.stop ≠ some .basis) :
        ∀ o ∈ (gs.foldl visit acc).value.support, o.1.stop ≠ some .basis := by
      induction gs generalizing acc with
      | nil => exact hacc
      | cons g gs ih =>
        apply ih
        intro o h
        dsimp only [visit] at h
        rw [Comp.value_bind] at h
        obtain ⟨⟨a, v⟩, ha, h⟩ := (PMF.mem_support_bind_iff ..).mp h
        split at h
        · simp only [Comp.value_pure, PMF.mem_support_pure_iff] at h
          subst o
          exact hacc (a,v) ha
        · split at h
          · rename_i e he
            simp only [costed_value, PMF.mem_support_pure_iff] at h
            subst o
            intro h
            cases h
            exact noBasis_guard _ _ he
          · rw [Comp.value_pay, value_mapC] at h
            obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
            exact terminalScan_no_basis _ _ _ _ o ho
    rw [← heq]
    refine aux labels (Comp.pure (⟨best,none⟩,rem)) ?_ ret hret
    intro a ha
    simp only [Comp.value_pure, PMF.mem_support_pure_iff] at ha
    subst a
    simp

private theorem noBasis_testDraws (m s fee : ℕ) (test : ℕ → Bool) (r : ℕ) :
    NoBasis (testDraws m s fee test r) := by
  induction r with
  | zero => exact noBasis_pure (by simp)
  | succ r ih =>
    rw [testDraws]
    apply noBasis_andThen (uniform_no_basis _ _)
    intro b
    apply noBasis_pay
    split
    · exact ih
    · exact noBasis_pure (by simp)

private theorem noBasis_primeTest (n S p r : ℕ) : NoBasis (primeTest n S p r) := by
  unfold primeTest
  split_ifs
  · exact noBasis_costed _ (by simp)
  · exact noBasis_costed _ (by simp)
  · exact noBasis_testDraws _ _ _ _ _ 

private theorem noBasis_primeLoop (n S Y r T : ℕ) : NoBasis (primeLoop n S Y r T) := by
  induction T with
  | zero => exact noBasis_costed _ (by simp)
  | succ T ih =>
    rw [primeLoop]
    apply noBasis_andThen (uniform_no_basis _ _)
    intro a
    apply noBasis_andThen (noBasis_primeTest _ _ _ _)
    intro passed
    apply noBasis_pay
    split
    · exact noBasis_pure (by simp)
    · exact ih

private theorem noBasis_preprocess {n S : ℕ} (red : Reduction) (ell : ℚ) (g : Gamma n)
    (hv : ValidInput g.basis)
    (hcheck : (Superlattice.exactColumnRadius (red.select g.basis) : ℚ) ≤ fmax n ell) :
    NoBasis (preprocess red S ell g) := by
  have hRv : (reduced red g.basis).value = PMF.pure (some (red.select g.basis)) := by
    rw [reduced, ite_eq_left hv, costed_value]
  simp [NoBasis, preprocess, Comp.value_bind, hRv, hcheck, costed_value]

private theorem exact_radius_le {n : ℕ} (A : RationalBasis n) (ell : ℚ) (hell : 0 ≤ ell)
    (hA : Preprocessing.columnRadius A ≤ Superlattice.startingCellRadius n ell) :
    (Superlattice.exactColumnRadius A : ℚ) ≤ fmax n ell := by
  rw [fmax_default]
  exact_mod_cast ((Superlattice.exact_basis_check_iff A ⟨ell, hell⟩).mpr hA)

private theorem preprocess_pass (L5 : Literature.EuclideanTransference)
    (L6 : Literature.BoxPeriodization) (sp : GammaSpan) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p)
    {g : Gamma a.n} (hs : Except.ok g ∈ (gamma a.B p).value.support) (hprime : p.Prime)
    (hgood : ¬badGamma a.B (chosenScale a.B a.valid) g) :
    NoBasis (preprocess red a.S (chosenScale a.B a.valid) g) := by
  let ell := chosenScale a.B a.valid
  have he := (chosenScale_spec a.B a.valid).1
  have hpos := scaleGrid_positive a.B a.valid.1 a.valid.2 he
  have hpEq := gamma_prime_tag hs
  have ⟨hd, hlat⟩ := sp a ell he g ⟨p, hp, hs⟩ (hpEq ▸ hprime)
  obtain ⟨_, u, _, hu, hlift⟩ := gamma_sample hprime a.valid.1 hs
  have hrep : latticeSubgroup g.basis = Superlattice.superlattice a.B g.p
      (sampleLift (fun i => (g.u i : ZMod g.p))) := by
    rw [hlat, hpEq, ← hu, hlift]
  have htheta := good_theta L6 hd hpos hrep hgood (List.mem_cons_self (a := ell))
  have valid : ValidInput g.basis := ⟨a.valid.1, hd⟩
  have geo : Preprocessing.Geometry g.basis (red.select g.basis) := by
    simpa [Preprocessing.Geometry, Preprocessing.reductionFactor, reductionFactor] using spec _ valid
  have hr := Superlattice.basis_check_of_dyadic_theta L6 L5 a.valid.1 hd geo
    (by exact_mod_cast hpos) (h_ge_two a.n) htheta
  exact noBasis_preprocess red ell g valid (exact_radius_le _ _ hpos.le hr)

private theorem not_bad {n : ℕ} {B : RationalBasis n} {v : Vec n}
    {o : Candidate B × Visit n}
    (h : (∀ p ∈ o.2.tested, p.Prime) → o.2.stop ≠ some .basis ∧
      (∀ g ∈ o.2.draw, ¬badGamma B o.2.ell g)) :
    o ∉ trialEvent B v .superlattice := by
  rintro ⟨hp, hs | ⟨g, hg, hb⟩⟩
  · exact (h hp).1 hs
  · exact (h hp).2 g hg hb

private theorem pure_safe {n : ℕ} {B : RationalBasis n} {v : Vec n}
    {o : Candidate B × Visit n} {e : ℝ≥0∞}
    (h : (∀ p ∈ o.2.tested, p.Prime) → o.2.stop ≠ some .basis ∧
      (∀ g ∈ o.2.draw, ¬badGamma B o.2.ell g)) :
    (Comp.pure o).value.toOuterMeasure (trialEvent B v .superlattice) ≤ e := by
  simp only [Comp.value_pure, PMF.toOuterMeasure_pure_apply, ite_eq_right (not_bad h)]
  exact zero_le

private theorem terminal_no_basis {n : ℕ} {B : RationalBasis n} (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (best : Candidate B) (out : SearchResult B)
    (ho : out ∈ (terminal d z xs ys best).value.support) : out.stop ≠ some .basis :=
  terminalWith_no_basis (overhead n (inputSize B)) (Wcap n (inputSize B)) d z xs ys best out ho

private theorem stage_safe {n : ℕ} {B : RationalBasis n} (target : Vec n) (ell : ℚ) (p : ℕ)
    (g : Gamma n) (good : p.Prime → ¬badGamma B ell g) (b : Candidate B)
    (rooted : Option (GridData n × Vec n))
    (trees : Option (List (Vec n) × List (Vec n))) {stop : Option Stop}
    (hs : p.Prime → stop ≠ some .basis) :
    (b, ⟨ell,stop,some p,some g,rooted,trees⟩) ∉ trialEvent B target .superlattice := by
  apply not_bad
  intro ht
  have hp : p.Prime := ht p (by simp)
  refine ⟨hs hp, ?_⟩
  intro x hx
  have heq : g = x := by simpa using hx
  subst x
  exact good hp

private theorem afterRoot_safe {n : ℕ} {B : RationalBasis n} (best : Candidate B)
    (ell : ℚ) (v : Vec n) (p : ℕ) (g : Gamma n) (d : GridData n) (z : Vec n)
    (good : p.Prime → ¬badGamma B ell g) :
    (trialAfterRoot best ⟨ell,none,some p,some g,none,none⟩ d z).value.toOuterMeasure
      (trialEvent B v .superlattice) ≤ 0 := by
  unfold trialAfterRoot
  apply answer_bind_le
  · intro e he
    apply pure_safe
    intro ht
    refine ⟨?_, ?_⟩
    · intro hh
      change some e = some .basis at hh
      cases hh
      exact noBasis_build _ _ _ _ he
    · intro x hx
      have heq : g = x := by simpa using hx
      subst x
      exact good (ht p (by simp))
  intro xs _
  apply answer_bind_le
  · intro e he
    apply pure_safe
    intro ht
    refine ⟨?_, ?_⟩
    · intro hh
      change some e = some .basis at hh
      cases hh
      exact noBasis_build _ _ _ _ he
    · intro x hx
      have heq : g = x := by simpa using hx
      subst x
      exact good (ht p (by simp))
  intro ys _
  rw [value_mapC, PMF.toOuterMeasure_map_apply]
  apply le_of_eq
  apply measure_eq_zero
  intro o ho
  exact stage_safe v ell p g good o.best (some (d,z)) (some (xs,ys))
    (fun _ => terminal_no_basis d z xs ys best o ho)

private theorem afterReduction_safe {n : ℕ} {B : RationalBasis n} (best : Candidate B)
    (ell : ℚ) (v : Vec n) (p : ℕ) (g g' : Gamma n)
    (good : p.Prime → ¬badGamma B ell g) :
    (trialAfterReduction best ⟨ell,none,some p,some g,none,none⟩ g').value.toOuterMeasure
      (trialEvent B v .superlattice) ≤ 0 := by
  unfold trialAfterReduction
  apply answer_bind_le
  · intro e he
    apply pure_safe
    intro ht
    refine ⟨?_, ?_⟩
    · intro hh
      change some e = some .basis at hh
      cases hh
      exact noBasis_root _ _ _ he
    · intro x hx
      have heq : g = x := by simpa using hx
      subst x
      exact good (ht p (by simp))
  rintro ⟨d,z⟩ _
  exact afterRoot_safe best ell v p g d z good

private theorem afterGamma_safe (L5 : Literature.EuclideanTransference) (L6 : Literature.BoxPeriodization)
    (sp : GammaSpan) (a : Input) (red : Reduction) (spec : ReductionSpec red)
    {p : ℕ} (hp : PrimeAt a (chosenScale a.B a.valid) p)
    {g : Gamma a.n} (hg : Except.ok g ∈ (gamma a.B p).value.support)
    (good : p.Prime → ¬badGamma a.B (chosenScale a.B a.valid) g) (best : Candidate a.B) :
    (trialAfterGamma red best ⟨chosenScale a.B a.valid,none,some p,some g,none,none⟩ g).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .superlattice) ≤ 0 := by
  unfold trialAfterGamma
  apply answer_bind_le
  · intro e he
    apply pure_safe
    intro ht
    have hp₀ : p.Prime := ht p (by simp)
    refine ⟨?_, ?_⟩
    · intro hh
      change some e = some .basis at hh
      cases hh
      exact preprocess_pass L5 L6 sp a red spec hp hg hp₀ (good hp₀) he
    · intro x hx
      have heq : g = x := by simpa using hx
      subst x
      exact good hp₀
  intro g' _
  exact afterReduction_safe best _ _ p g g' good

private theorem afterPrime_bad_le (L4 : Literature.CubeMinkowski) (L5 : Literature.EuclideanTransference)
    (L6 : Literature.BoxPeriodization) (sp : GammaSpan) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (best : Candidate a.B) {p : ℕ}
    (hp : PrimeAt a (chosenScale a.B a.valid) p) :
    (trialAfterPrime red best (chosenScale a.B a.valid) p).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .superlattice) ≤ 1/18 := by
  let ell := chosenScale a.B a.valid
  let E : Set (Answer (Gamma a.n)) := {o | p.Prime ∧ o ∈ okEvent {g | badGamma a.B ell g}}
  have hE : (gamma a.B p).value.toOuterMeasure E ≤ 1/18 := by
    by_cases hprime : p.Prime
    · exact ((gamma a.B p).value.toOuterMeasure.mono (show E ⊆ _ from fun _ hx => hx.2)).trans
        (gamma_bad_le L4 L6 a hprime hp)
    · have he : E = ∅ := by ext o; simp [E, hprime]
      simp [he]
  unfold trialAfterPrime
  refine (measure_le_add_of_comp_bind _ _ E _ (1/18) 0 hE ?_).trans (by rw [add_zero])
  intro ans hs hsafe
  cases ans with
  | error e =>
    apply pure_safe
    intro _
    have hn : e ≠ .basis := fun h => noBasis_gamma _ _ (h ▸ hs)
    simp [hn]
  | ok g =>
    have good (hprime : p.Prime) : ¬badGamma a.B ell g := fun h =>
      hsafe ⟨hprime, ⟨g, h, rfl⟩⟩
    exact afterGamma_safe L5 L6 sp a red spec hp hs good best

private theorem trial_bad_le (L4 : Literature.CubeMinkowski) (L5 : Literature.EuclideanTransference)
    (L6 : Literature.BoxPeriodization) (sp : GammaSpan) (a : Input) (red : Reduction)
    (spec : ReductionSpec red) (best : Candidate a.B) :
    (trial red (chosenScale a.B a.valid) best).value.toOuterMeasure
      (trialEvent a.B (target a.B a.valid) .superlattice) ≤ 1/18 := by
  rw [trial_steps]
  apply answer_bind_le
  · intro e he
    apply pure_safe
    intro _
    refine ⟨?_, by simp⟩
    simpa using fun h => noBasis_primeLoop _ _ _ _ _ (h ▸ he)
  intro p hp
  exact afterPrime_bad_le L4 L5 L6 sp a red spec best hp

end SuperlatticeLoss

variable (image : Image)

theorem superlatticeLoss_holds : Literature.CubeMinkowski → Literature.EuclideanTransference → Literature.BoxPeriodization →
    GammaSpan → ForReductions fun r => LossAt r .superlattice image.cutoff.value := by
  intro L4 L5 L6 span red spec a _
  apply basic_bad_le a.valid red .superlattice (1/18)
  exact SuperlatticeLoss.trial_bad_le L4 L5 L6 span a red spec

end LinftySVP.Layered.Main
