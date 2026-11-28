import LinftySVP.Layered.Proofs.StopProbability
import LinftySVP.Layered.Proofs.MillerRabin
import LinftySVP.Layered.Proofs.WeakPrimeDensity

/-! The finite prime search charges an exhausted loop and an accepted composite
to the prime event. Sampling timeouts are charged separately. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Model LossProbability StopProbability
open scoped Classical ENNReal

set_option maxHeartbeats 1200000
set_option Elab.async false

namespace PrimeLoss

open private dyadic_prime_count_lower from LinftySVP.Layered.Proofs.WeakPrimeDensity

private theorem log_bound (Y : ℕ) (hY : 16384 ≤ Y) :
    Real.log (2 * (Y : ℝ)) ≤ (Real.log 4 / 24) * Real.sqrt (2 * (Y : ℝ)) := by
  let x : ℝ := 2 * Y
  let u : ℝ := Real.sqrt (32768 : ℝ)
  let v := Real.sqrt x / u
  have hx : (32768 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 32768 ≤ 2 * Y by omega)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 1 ≤ v := (le_div_iff₀ hu).mpr (by simpa [u] using Real.sqrt_le_sqrt hx)
  have hvs : x = 32768 * v ^ 2 := by
    dsimp [v]
    rw [div_pow, Real.sq_sqrt (by positivity), show u ^ 2 = 32768 by
      exact Real.sq_sqrt (by norm_num)]
    ring
  have hl : Real.log (32768 : ℝ) = 15 * Real.log 2 := by
    rw [show (32768 : ℝ) = 2 ^ 15 by norm_num, Real.log_pow]
    norm_num
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog : 2 ≤ Real.log (32768 : ℝ) := by rw [hl]; linarith [Real.log_two_gt_d9]
  have hroot : (180 : ℝ) ≤ u := by
    have hle := Real.sqrt_le_sqrt (show (32400 : ℝ) ≤ 32768 by norm_num)
    rwa [show (32400 : ℝ) = 180 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hle
  change Real.log x ≤ (Real.log 4 / 24) * Real.sqrt x
  calc
    Real.log x = Real.log (32768 : ℝ) + 2 * Real.log v := by
      rw [hvs, Real.log_mul (by norm_num) (by positivity : v ^ 2 ≠ 0), Real.log_pow]
      norm_num
    _ ≤ Real.log (32768 : ℝ) + 2 * (v - 1) := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hv)]
    _ ≤ Real.log (32768 : ℝ) * v := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (sub_nonneg.mpr hv)]
    _ ≤ (Real.log 4 / 24) * u * v := by
      rw [hl, hl4]
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hv)
      nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (sub_nonneg.mpr hroot)]
    _ = _ := by dsimp [v]; field_simp

private theorem trialBudget (n Y : ℕ) (hn : 1 ≤ n) (hY : 2 ≤ Y) :
    4 ≤ (primeTrials n Y : ℝ) * Literature.dyadicPrimeFraction Y := by
  let b := addressBits (2 * Y)
  let a := n + h n + 12
  have hbits : 2 * Y < 2 ^ b := Nat.size_le.mp le_rfl
  have ha : 16 ≤ a := by
    suffices hh : 3 ≤ h n by dsimp [a]; omega
    have hp := parameter_le_two_pow_h n
    have hm := Nat.mul_le_mul (Q_ge_four n)
      (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 10)
    have hbad (hle : h n ≤ 2) := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    by_contra! hc
    specialize hbad (by omega)
    norm_num at hm hbad
    omega
  have hA : (16 : ℝ) ≤ a := by exact_mod_cast ha
  have hT : (primeTrials n Y : ℝ) = ((a : ℝ) * (b + 1)) ^ 2 := by
    simp [primeTrials, a, b, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  by_cases hlarge : 16384 ≤ Y
  · let density : Literature.WeakPrimeDensity :=
      ⟨Real.log 4 / 12, by positivity, 16384, by decide,
        fun y hy => dyadic_prime_count_lower y (by omega) (log_bound y hy)⟩
    have hd := density.oneDraw_lower hlarge
    change (Real.log 4 / 12) / (2 * Real.log (Y : ℝ)) ≤ _ at hd
    have hlp : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
    have hl := Real.log_le_log (show (0 : ℝ) < Y by positivity)
      (show (Y : ℝ) ≤ (2 : ℝ) ^ b by exact_mod_cast (show Y ≤ 2 ^ b by omega))
    rw [Real.log_pow] at hl
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hfrac : 1 / (12 * (b + 1) : ℝ) ≤ Literature.dyadicPrimeFraction Y := by
      refine le_trans ?_ hd
      rw [h4]
      apply (div_le_div_iff₀ (by positivity) (mul_pos two_pos hlp)).mpr
      nlinarith [Real.log_two_gt_d9]
    rw [hT]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hfrac (by positivity))
    have hK : (16 : ℝ) * (b + 1) ≤ (a : ℝ) * (b + 1) := by gcongr
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (b : ℝ)]
  · obtain ⟨p, hp, hpY, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul Y (by omega)
    have hc : 1 ≤ (Literature.primesInDyadicInterval Y).card :=
      Finset.card_pos.mpr ⟨p, Literature.mem_primesInDyadicInterval.mpr ⟨hpY.le, hp2, hp⟩⟩
    have hb : b ≤ 15 := Nat.size_le.mpr (by norm_num; omega)
    have hy : Y + 1 ≤ 64 * (b + 1) ^ 2 := by
      have hbcap : 2 ^ b ≤ 128 * (b + 1) ^ 2 := by
        interval_cases b <;> decide
      omega
    unfold Literature.dyadicPrimeFraction
    rw [hT]
    calc
      (4 : ℝ) ≤ (16 * (b + 1)) ^ 2 * (1 / ((Y + 1 : ℕ) : ℝ)) := by
        rw [mul_one_div]
        apply (le_div_iff₀ (by positivity)).mpr
        exact_mod_cast (by nlinarith : 4 * (Y + 1) ≤ (16 * (b + 1)) ^ 2)
      _ ≤ _ := by
        gcongr
        exact_mod_cast hc

private theorem miss_budget (n Y : ℕ) (hn : 1 ≤ n) (hY : 2 ≤ Y) :
    ENNReal.ofReal (1 - Literature.dyadicPrimeFraction Y) ^ primeTrials n Y ≤ 1/36 := by
  let p := Literature.dyadicPrimeFraction Y
  have hp : 0 ≤ 1 - p := sub_nonneg.mpr (Literature.dyadicPrimeFraction_le_one Y)
  have hpow : (1 - p) ^ primeTrials n Y ≤ Real.exp (-4) := by
    calc
      _ ≤ (Real.exp (-p)) ^ primeTrials n Y :=
        pow_le_pow_left₀ hp (Real.one_sub_le_exp_neg p) _
      _ = Real.exp (-(primeTrials n Y : ℝ) * p) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [trialBudget n Y hn hY])
  have hx : Real.exp (-4) ≤ 1 / 36 := by
    have h : (36 : ℝ) ≤ Real.exp 4 := by
      calc
        _ ≤ (5 / 2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h
  rw [← ENNReal.ofReal_pow hp]
  refine (ENNReal.ofReal_le_ofReal (hpow.trans hx)).trans ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private theorem composite_budget (n T : ℕ) :
    (T : ℝ≥0∞) * ((4 : ℝ≥0∞)⁻¹)^mrRounds n T ≤ 1/36 := by
  have hb : T ≤ 2 ^ addressBits T := (Nat.size_le.mp le_rfl).le
  have hc : (T : ℝ) ≤ (4 : ℝ) ^ addressBits T := by
    exact_mod_cast hb.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  have ht : (4 : ℝ) ^ (n+12) ≥ 36 := by
    exact (show (36 : ℝ) ≤ 4 ^ (3 : ℕ) by norm_num).trans
      (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 3 ≤ n+12))
  have h36 : (1 / 36 : ℝ≥0∞).toReal = 1 / 36 := by norm_num
  rw [h36, inv_pow, ← div_eq_mul_inv, mrRounds, pow_add]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (addressBits T))]

private theorem ideal_miss (Y : ℕ) :
    (idealIndex (Y+1)).toOuterMeasure {i | ¬ (Y+i).Prime} =
      ENNReal.ofReal (1 - Literature.dyadicPrimeFraction Y) := by
  let P : Fin (Y+1) → Prop := fun i => (Y+i.val).Prime
  let s := Finset.univ.filter P
  let t := Finset.univ.filter (fun i => ¬ P i)
  let D := Literature.primesInDyadicInterval Y
  have hs : s.card = D.card := by
    refine Finset.card_bij (fun i _ => Y + i.val) ?_ ?_ ?_
    · intro i hi
      have hp := (Finset.mem_filter.mp hi).2
      exact Literature.mem_primesInDyadicInterval.mpr ⟨by omega, by have := i.isLt; omega, hp⟩
    · intro i _ j _ h
      exact Fin.ext (Nat.add_left_cancel h)
    · intro p hp
      obtain ⟨h₁, h₂, hpr⟩ := Literature.mem_primesInDyadicInterval.mp hp
      refine ⟨⟨p-Y, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change (Y + (p-Y)).Prime
        rwa [show Y + (p-Y) = p by omega]
      · change Y + (p-Y) = p
        omega
  have ht : s.card + t.card = Y+1 := by
    simpa [s,t] using (Finset.card_filter_add_card_filter_not (s := Finset.univ) P)
  rw [idealIndex_eq_map_fin (Nat.succ_pos Y), PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq,
    Grid.uniformPMF_apply, Fintype.card_fin, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (t.card : ℝ≥0∞) * ((Y+1 : ℕ) : ℝ≥0∞)⁻¹ =
    ENNReal.ofReal (1 - Literature.dyadicPrimeFraction Y)
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (Literature.dyadicPrimeFraction_le_one Y))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  change (t.card : ℝ) * ((Y+1 : ℕ) : ℝ)⁻¹ = 1 - (D.card : ℝ) / (Y+1 : ℕ)
  have hcard : (D.card : ℝ) + t.card = (Y+1 : ℕ) := by exact_mod_cast (hs ▸ ht)
  field_simp
  linarith

private theorem testDraws_no_false (m s fee : ℕ) (test : ℕ → Bool)
    (htest : ∀ b < m, test b = true) (r : ℕ) :
    Except.ok false ∉ (testDraws m s fee test r).value.support := by
  induction r with
  | zero => simp [testDraws]
  | succ r ih =>
    rw [testDraws, andThen, Comp.value_bind]
    intro h
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).mp h
    cases a with
    | error e => simpa using h
    | ok b => exact ih (by simpa [htest b (uniform_lt ha)] using h)

private theorem primeTest_no_false (n S p r : ℕ) (hp : p.Prime) :
    Except.ok false ∉ (primeTest n S p r).value.support := by
  unfold primeTest
  split_ifs with h₂ hb
  · simp
  · have := hp.two_le
    have := hp.mod_two_eq_one_iff_ne_two.mpr h₂
    omega
  · apply testDraws_no_false
    intro b hb
    have hne : ((b+1 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    letI : Fact p.Prime := ⟨hp⟩
    exact (Proofs.MillerRabin.strongBase_iff_spp p (b+1) (by omega)).mpr (SPP.of_prime hne)

private theorem testDraws_no_prime (m s fee : ℕ) (test : ℕ → Bool) (r : ℕ) :
    avoids (testDraws m s fee test r) .prime := by
  induction r with
  | zero => exact avoids_pure (by simp)
  | succ r ih =>
    rw [testDraws]
    apply avoids_andThen (uniform_avoids (by decide))
    intro b _
    apply avoids_pay
    split
    · exact ih
    · exact avoids_pure (by simp)

private theorem primeTest_no_prime (n S p r : ℕ) :
    avoids (primeTest n S p r) .prime := by
  unfold primeTest
  split_ifs
  · exact avoids_costed _ (by simp)
  · exact avoids_costed _ (by simp)
  · exact testDraws_no_prime _ _ _ _ _

private theorem measure_bind_le_mul {α β : Type} (p : PMF α) (f : α → PMF β)
    (C : Set α) (E : Set β) (u : ℝ≥0∞)
    (h : ∀ a ∈ p.support, (f a).toOuterMeasure E ≤ if a ∈ C then u else 0) :
    (p.bind f).toOuterMeasure E ≤ p.toOuterMeasure C * u := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ p.support
  · have hx' := h x hx
    by_cases hc : x ∈ C
    · simp only [Set.indicator_of_mem hc]
      exact mul_le_mul_of_nonneg_left (by simpa only [hc, ite_true] using hx') (zero_le)
    · rw [Set.indicator_of_notMem hc, zero_mul]
      have hzero : (f x).toOuterMeasure E = 0 :=
        le_zero_iff.mp (by simpa only [hc, ite_false] using hx')
      rw [hzero, mul_zero]
  · rw [PMF.mem_support_iff, not_ne_iff] at hx
    by_cases hc : x ∈ C <;> simp [Set.indicator_apply, hc, hx]

private def retry (n S p r : ℕ) (rest : Comp (Answer ℕ)) : Comp (Answer ℕ) :=
  andThen (primeTest n S p r) fun pass =>
    Comp.pay (overhead n S) (if pass then Comp.pure (.ok p) else rest)

private theorem retry_le (n S p r : ℕ) (rest : Comp (Answer ℕ)) (u : ℝ≥0∞)
    (hu : rest.value.toOuterMeasure (errorEvent ℕ .prime) ≤ u) :
    (retry n S p r rest).value.toOuterMeasure (errorEvent ℕ .prime) ≤ if p.Prime then 0 else u := by
  unfold retry andThen
  apply answer_bind_le
  · intro i hi
    have hne : i ≠ .prime := fun h => primeTest_no_prime n S p r (h ▸ hi)
    simp [errorEvent, PMF.toOuterMeasure_pure_apply, hne]
  · intro pass hp
    rw [Comp.value_pay]
    cases pass
    · have hnp : ¬p.Prime := fun h => primeTest_no_false n S p r h hp
      simpa only [Bool.false_eq_true, ite_false, hnp] using hu
    · simp [errorEvent, PMF.toOuterMeasure_pure_apply]

private theorem candidate_le_of_mass (c : Comp (Answer ℕ)) (n S Y r : ℕ)
    (rest : Comp (Answer ℕ)) (u m : ℝ≥0∞)
    (hu : rest.value.toOuterMeasure (errorEvent ℕ .prime) ≤ u)
    (hno : avoids c .prime)
    (hC : c.value.toOuterMeasure (okEvent {a | ¬ (Y+a).Prime}) ≤ m) :
    (andThen c (fun a => retry n S (Y+a) r rest)).value.toOuterMeasure
      (errorEvent ℕ .prime) ≤ m * u := by
  let C : Set (Answer ℕ) := okEvent {a | ¬ (Y+a).Prime}
  rw [andThen, Comp.value_bind]
  refine (measure_bind_le_mul _ _ C _ u ?_).trans (mul_le_mul_of_nonneg_right hC (zero_le))
  rintro (i | a) hi
  · have hne : i ≠ .prime := fun h => hno (h ▸ hi)
    simp [C, errorEvent, PMF.toOuterMeasure_pure_apply, hne]
  · change (retry n S (Y+a) r rest).value.toOuterMeasure (errorEvent ℕ .prime) ≤ _
    have h := retry_le n S (Y+a) r rest u hu
    by_cases hp : (Y+a).Prime <;> simpa only [C, ok_mem_okEvent, Set.mem_ofPred_eq, hp,
      not_true_eq_false, not_false_eq_true, ite_true, ite_false] using h

private theorem miss_probability (n S Y r T : ℕ) :
    (primeLoop n S Y r T).value.toOuterMeasure (errorEvent ℕ .prime) ≤
      ENNReal.ofReal (1 - Literature.dyadicPrimeFraction Y)^T := by
  induction T with
  | zero => simp [primeLoop, errorEvent, PMF.toOuterMeasure_pure_apply]
  | succ T ih =>
    rw [pow_succ']
    have hC := (uniform_event_le (Y+1) (attempts n S) (Nat.succ_pos Y)
      {a | ¬(Y+a).Prime}).trans (ideal_miss Y).le
    exact candidate_le_of_mass (uniform (Y+1) (attempts n S)) n S Y r _ _ _ ih
      (uniform_avoids (by decide : Stop.prime ≠ .random)) hC

private theorem stop_ne {n : ℕ} {B : RationalBasis n} {b : Candidate B} {v : Visit n}
    {i e : Stop} (hi : i ≠ e) (out : Candidate B × Visit n)
    (ho : out ∈ (stopVisit b v i).value.support) :
    out.2.tested = v.tested ∧ out.2.stop ≠ some e := by
  simp only [stopVisit, Comp.value_pure, PMF.mem_support_pure_iff] at ho
  subst out
  exact ⟨rfl, by simpa using hi⟩

private theorem passed_safe {n : ℕ} {B : RationalBasis n} (red : Reduction)
    (b : Candidate B) (ell : ℚ) (p : ℕ) (out : Candidate B × Visit n)
    (ho : out ∈ (trialAfterPrime red b ell p).value.support) :
    out.2.tested = some p ∧ out.2.stop ≠ some .prime := by
  simp only [trialAfterPrime, Comp.value_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨g, hg, ho⟩ := ho
  rcases g with e | g
  · exact stop_ne (e := .prime) (fun h => gamma_avoids B p (by decide : Stop.prime ≠ .random) (by simpa only [h] using hg)) out ho
  simp only [trialAfterGamma, Comp.value_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨g', hg', ho⟩ := ho
  rcases g' with e | g'
  · exact stop_ne (e := .prime) (fun h => preprocess_avoids red g ell (by decide : Stop.prime ≠ .basis) (by simpa only [h] using hg')) out ho
  simp only [trialAfterReduction, Comp.value_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨d, hd, ho⟩ := ho
  rcases d with e | ⟨d,z⟩
  · exact stop_ne (e := .prime) (fun h => root_avoids B g' ell (by decide : Stop.prime ≠ .random) (by simpa only [h] using hd)) out ho
  simp only [trialAfterRoot, Comp.value_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨xs, hx, ho⟩ := ho
  rcases xs with e | xs
  · exact stop_ne (e := .prime) (fun h => build_avoids _ _ _ _ (e := .prime) (by decide) (by decide) (by decide) (by simpa only [h] using hx)) out ho
  simp only [Comp.value_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨ys, hy, ho⟩ := ho
  rcases ys with e | ys
  · exact stop_ne (e := .prime) (fun h => build_avoids _ _ _ _ (e := .prime) (by decide) (by decide) (by decide) (by simpa only [h] using hy)) out ho
  rw [value_mapC] at ho
  obtain ⟨res, hr, rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
  exact ⟨rfl, terminal_stop d z xs ys b .prime (by decide) res hr⟩

private def primeEvent : Set (Answer ℕ) :=
  {o | ∃ p, o = .ok p ∧ ¬p.Prime} ∪ errorEvent ℕ .prime

private theorem search_mass (n S Y : ℕ) (hn : 1 ≤ n) (hY : 2 ≤ Y) (he : CompositeAcceptance) :
    (primeLoop n S Y (mrRounds n (primeTrials n Y)) (primeTrials n Y)).value.toOuterMeasure
      primeEvent ≤ 1/18 := by
  let T := primeTrials n Y
  let r := mrRounds n T
  let p := (primeLoop n S Y r T).value
  let E : Set (Answer ℕ) := {o | ∃ p, o = .ok p ∧ ¬p.Prime}
  let F := errorEvent ℕ .prime
  have hc : p.toOuterMeasure E ≤ 1/36 := (he n S Y r T).trans (composite_budget n T)
  have hm : p.toOuterMeasure F ≤ 1/36 :=
    (miss_probability n S Y r T).trans (miss_budget n Y hn hY)
  refine (MeasureTheory.measure_union_le E F).trans ((add_le_add hc hm).trans ?_)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add]

private theorem trial_of_mass {n : ℕ} {B : RationalBasis n} (v : Vec n) (ell : ℚ)
    (red : Reduction) (best : Candidate B) (c : Comp (Answer ℕ))
    (hc : c.value.toOuterMeasure primeEvent ≤ 1/18) :
    (c.bind (fun | .error e => stopVisit best {ell := ell} e
                 | .ok p => trialAfterPrime red best ell p)).value.toOuterMeasure
      (trialEvent B v .prime) ≤ 1/18 := by
  refine (measure_le_add_of_comp_bind _ _ primeEvent _ (1/18) 0 hc ?_).trans (by simp)
  intro o _ ho
  apply le_of_eq
  apply measure_eq_zero
  intro res hr
  rcases o with e | p
  · have hne : e ≠ .prime := fun h => ho (Or.inr (by simp [errorEvent, h]))
    simp only [stopVisit, Comp.value_pure, PMF.mem_support_pure_iff] at hr
    subst res
    simp [trialEvent, badVisit, hne]
  · have hp : p.Prime := by
      by_contra hn
      exact ho (Or.inl ⟨p, rfl, hn⟩)
    obtain ⟨ht, hs⟩ := passed_safe _ _ _ _ _ hr
    simp [trialEvent, badVisit, ht, hs, hp]

private theorem search_le {n : ℕ} (B : RationalBasis n) (hn : 1 ≤ n) (ell : ℚ)
    (he : CompositeAcceptance) : (primeSearch B ell).value.toOuterMeasure primeEvent ≤ 1/18 := by
  unfold primeSearch
  exact search_mass n (inputSize B) (primeSearchLower B ell) hn (primeSearchLower_ge_two B ell) he

private theorem trial_le {n : ℕ} {B : RationalBasis n} (hn : 1 ≤ n) (he : CompositeAcceptance)
    (v : Vec n) (ell : ℚ) (red : Reduction) (best : Candidate B) :
    (trial red ell best).value.toOuterMeasure (trialEvent B v .prime) ≤ 1/18 := by
  rw [trial_steps]
  exact trial_of_mass v ell red best (primeSearch B ell) (search_le B hn ell he)

end PrimeLoss

variable (image : Image)

theorem primeLoss_holds : Nonempty Literature.WeakPrimeDensity → CompositeAcceptance →
    ForReductions fun r => LossAt r .prime image.cutoff.value := by
  intro _ he red _ a _
  apply basic_bad_le a.valid red .prime (1/18)
  exact fun best => PrimeLoss.trial_le a.valid.1 he (target a.B a.valid) (chosenScale a.B a.valid) red best

end LinftySVP.Layered.Main
