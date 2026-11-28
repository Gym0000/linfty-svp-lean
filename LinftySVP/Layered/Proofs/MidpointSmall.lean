import LinftySVP.Layered.Proofs.LossGeometry

/-! At small dimensions the deleted-region estimate is too coarse. The
surviving set contains a disjoint family of corner boxes of aligned width. -/

noncomputable section
namespace LinftySVP.Layered.Main.MidpointSmall

open Algorithm Model LossProbability SuperlatticeLoss LossGeometry _root_.LinftySVP.Geometry
open Superlattice (expected_sinc_mass_le_real)
open Superlattice.GoodEvent
open scoped Classical ENNReal BigOperators

def slack (n : ℕ) : ℚ := if n = 1 then 0 else rationalEta n

def side (n : ℕ) (ell : ℚ) : ℚ := (1 - slack n) * ell / 2

private theorem slack_bounds {n : ℕ} (hn : 1 ≤ n) : 0 ≤ slack n ∧ slack n ≤ 1/8 := by
  unfold slack
  split_ifs with h
  · norm_num
  · have hn' : (2 : ℚ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    unfold rationalEta
    refine ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_⟩
    rw [← show (2 : ℚ)^3 = 8 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) hn' 3

theorem side_bounds {n : ℕ} (hn : 1 ≤ n) {ell : ℚ} (he : 0 < ell) :
    ell/4 ≤ side n ell ∧ 2 * side n ell ≤ ell := by
  obtain ⟨h₀, h₁⟩ := slack_bounds hn
  unfold side
  constructor <;> nlinarith [mul_nonneg he.le h₀, mul_nonneg he.le (sub_nonneg.mpr h₁)]

private theorem target_coord (a : Input) (i : Fin a.n) :
    |target a.B a.valid i| ≤ (1 + slack a.n) * chosenScale a.B a.valid := by
  by_cases hn : a.n = 1
  · obtain ⟨n, B, hb⟩ := a
    dsimp only at hn
    subst n
    have hv := (exists_isShortestInfinity B hb.1 hb.2).choose_spec
    change IsShortestInfinity B (target B hb) at hv
    have hc := abs_coord_le_infNorm (target B hb) i
    rw [hv.infNorm_eq_shortestLength, ← chosenScale_one B hb] at hc
    simpa [slack] using (show |target B hb i| ≤ chosenScale B hb by exact_mod_cast hc)
  · rw [slack, ite_eq_right hn]
    exact shortest_target_coordinate_bound (exists_isShortestInfinity a.B a.valid.1 a.valid.2).choose_spec
      (chosenScale_spec a.B a.valid).2.2 i

private theorem side_aligned {n : ℕ} {d : GridData n} (hn : 1 ≤ n) (hd : Admissible d) :
    ∃ m : ℕ, side n d.ell = m * d.delta := by
  have hδ := hd.2.1
  have hpos := lt_of_lt_of_le (by linarith [hd.1] : 0 < d.ell / 4) (side_bounds hn hd.1).1
  obtain ⟨v, hv⟩ := hd.2.2.2.2.2.1
  have hve := (div_eq_iff (by positivity : 2*d.delta ≠ 0)).mp hv
  suffices hh : ∃ z : ℤ, side n d.ell = (z : ℚ)*d.delta by
    obtain ⟨z, h⟩ := hh
    have hz : 0 ≤ z := by
      exact_mod_cast (nonneg_of_mul_nonneg_left (h ▸ hpos.le) hδ)
    have hz' : (z.toNat : ℚ) = (z : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hz
    exact ⟨z.toNat, by rw [hz']; exact h⟩
  by_cases h : n = 1
  · refine ⟨v, ?_⟩
    simp only [side, slack, ite_eq_left h, sub_zero, one_mul]
    linarith [hve]
  · obtain ⟨u, hu⟩ := hd.2.2.2.2.2.2.1 0 (Nat.zero_le _)
    have hue := (div_eq_iff (by positivity : 6*d.delta ≠ 0)).mp hu
    simp only [rationalWidth, pow_zero, mul_one] at hue
    refine ⟨2*v-3*u, ?_⟩
    simp only [side, slack, ite_eq_right h, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linarith [hve, hue]

private def cornerLower {n : ℕ} (ell w : ℚ) (v : Vec n) (b : Fin n → Bool) (i : Fin n) :=
  if b i then v i/2 + ell/2 - w else v i/2 - ell/2

private theorem cornerCount_sum_le {n : ℕ} {δ ell : ℚ} (hδ : 0 < δ) (hell : 0 < ell)
    (hn : 1 ≤ n) (v : Vec n)
    (hv : ∀ i, |v i| ≤ (1 + slack n) * ell) (B : RationalBasis n) (c : Grid.GridQuotient B δ) :
    (∑ b : Fin n → Bool, boxCount B δ
      (fun i => 2 * cornerLower ell (side n ell) v b i + side n ell) (side n ell) c) ≤
        targetCount B δ ell v c := by
  let w := side n ell
  let lower := cornerLower ell w v
  let S := fun b => (gridBoxPoints δ (lower b) w).filter (fun x => Grid.classOf B δ x = c)
  have hw := side_bounds hn hell
  have hwl : w ≤ ell := by linarith [hw.1, hw.2]
  have hwdef : 2*w = (1 - slack n) * ell := by dsimp [w, side]; ring
  have hdis : ((Finset.univ : Finset (Fin n → Bool)) : Set _).PairwiseDisjoint S := by
    intro b _ b' _ hne
    apply Finset.disjoint_left.mpr
    intro x hb hb'
    have hh : ∃ i, b i ≠ b' i := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨i, hi⟩ := hh
    have h₁ := (mem_gridBoxPoints hδ).mp ((Finset.mem_filter.mp hb).1) i
    have h₂ := (mem_gridBoxPoints hδ).mp ((Finset.mem_filter.mp hb').1) i
    dsimp only [lower, cornerLower] at h₁ h₂
    cases hb₁ : b i <;> cases hb₂ : b' i <;>
      simp [hb₁, hb₂, Set.mem_Ico] at hi h₁ h₂ <;>
      linarith [h₁.1, h₁.2, h₂.1, h₂.2, hw.2]
  have hsub : Finset.univ.biUnion S ⊆
      (targetPoints δ ell v).filter (fun x => Grid.classOf B δ x = c) := by
    intro x hx
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hb
    apply Finset.mem_filter.mpr
    refine ⟨(mem_targetPoints hδ v x).2 ⟨?_, ?_⟩, hc⟩
    · intro i
      have hi := (mem_gridBoxPoints hδ).mp hx i
      dsimp only [lower, cornerLower] at hi
      change -(ell/2) ≤ x.val i - v i / 2 ∧ x.val i - v i / 2 < ell/2
      cases hb : b i <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at hi <;>
        constructor <;> linarith [hi.1, hi.2]
    · intro i
      have hi := (mem_gridBoxPoints hδ).mp hx i
      have hv' := abs_le.mp (hv i)
      dsimp only [lower, cornerLower] at hi
      change (- (ell/2) ≤ x.val i ∧ x.val i < ell/2) ∨
        (- (ell/2) ≤ x.val i - v i ∧ x.val i - v i < ell/2)
      cases hb : b i <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at hi
      · by_cases hp : 0 ≤ v i
        · left; constructor <;> linarith [hi.1, hi.2, hv'.2]
        · right; constructor <;> linarith [hi.1, hi.2, hv'.1]
      · by_cases hp : 0 ≤ v i
        · right; constructor <;> linarith [hi.1, hi.2, hv'.2]
        · left; constructor <;> linarith [hi.1, hi.2, hv'.1]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis] at hc
  refine le_trans (le_of_eq ?_) hc
  apply Finset.sum_congr rfl
  intro b _
  unfold boxCount fiberCount
  change _ = ((gridBoxPoints δ (lower b) w).filter _).card
  have hs : (fun i => (2 * lower b i + w)/2 - w/2) = lower b := by
    funext i
    ring
  rw [hs]

private theorem corner_volume {n : ℕ} (hn : 1 ≤ n) {ell : ℚ} (hell : 0 < ell) :
    (3/4 : ℝ) * (ell : ℝ)^n ≤ (2 : ℝ)^n * (side n ell : ℝ)^n := by
  let t : ℝ := slack n
  have ht : 0 ≤ t ∧ t ≤ 1/8 := by
    obtain ⟨h₀, h₁⟩ := slack_bounds hn
    refine ⟨Rat.cast_nonneg.mpr h₀, ?_⟩
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr h₁
  have hnt : (n : ℝ) * t ≤ 1/4 := by
    by_cases h : n = 1
    · norm_num [t, slack, h]
    · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have he : t = 1 / (n : ℝ)^3 := by
        simp [t, slack, h, rationalEta]
      rw [he]
      have hnn : (n : ℝ) ≠ 0 := by linarith
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith)
        (show 0 ≤ (n : ℝ) by positivity)]
  have hc : (3/4 : ℝ) ≤ (1-t)^n := by
    rw [sub_eq_add_neg]
    calc
      _ ≤ 1 + n * (-t) := by linarith
      _ ≤ _ := one_add_mul_le_pow (a := -t) (by linarith : -2 ≤ -t) n
  have hside : 2 * (side n ell : ℝ) = (1-t) * ell := by
    dsimp [side, t]
    push_cast
    ring
  rw [← mul_pow, hside, mul_pow]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

private theorem short_theta_le (L6 : Literature.BoxPeriodization)
    {n : ℕ} (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ shortestLength B) :
    Analysis.theta B R ≤ covolume B / R^n := by
  let lam := shortestLength B
  have hlam : 0 < lam := shortestLength_pos B hn hB
  have hratio : 0 ≤ R/lam ∧ R/lam ≤ 1 := ⟨by positivity, (div_le_one hlam).2 hR'⟩
  have ht : tentMass (R/lam) = R/lam := by
    rw [tentMass, tsum_eq_single 0]
    · simp [tent, hratio.1]
    · intro z hz
      exact tent_eq_zero_of_le_abs (hratio.2.trans (by exact_mod_cast Int.one_le_abs hz))
  have hp := separated_tent_sum_le hlam hR.le (realLattice_cubeSeparated B hn)
  rw [ht] at hp
  have he : lam ^ n * (R/lam)^n = R^n := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [he] at hp
  have hmass : Analysis.latticeTentMass B R ≤ R^n := by
    rw [Analysis.latticeTentMass_eq_real B R]
    exact hp
  have hm := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ covolume B / R^(2*n) from div_nonneg (covolume_nonneg B) (pow_nonneg hR.le _))
  have heq : covolume B / R^(2*n) * R^n = covolume B / R^n := by
    rw [two_mul, pow_add]
    field_simp
  rw [heq] at hm
  linarith [Analysis.theta_tent_identity L6 B hB R hR]

private theorem sample_mean_side (L6 : Literature.BoxPeriodization) (a : Input)
    {p : ℕ} [Fact p.Prime] (hp : PrimeAt a (chosenScale a.B a.valid) p) (hn : a.n ≤ 8) :
    let R := (side a.n (chosenScale a.B a.valid) : ℝ)
    (1 / ((p ^ a.n - 1 : ℕ) : ℝ)) *
      (∑ u ∈ Finset.univ.erase (0 : GFH26a.V a.n p), sampledTheta a.B p R u) ≤
        65537 / (2 : ℝ)^(4*h a.n) := by
  let ell := chosenScale a.B a.valid
  let R := (side a.n ell : ℝ)
  have he := chosenScale_spec a.B a.valid
  have hell := scaleGrid_positive a.B a.valid.1 a.valid.2 he.1
  have heR : 0 < (ell : ℝ) := by exact_mod_cast hell
  have hw := side_bounds a.valid.1 hell
  have hl : (ell : ℝ) / 4 ≤ R := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hw.1
  have hr : R ≤ (ell : ℝ) := by
    have hh : 2*R ≤ (ell : ℝ) := by
      simpa only [Rat.cast_mul, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hw.2
    linarith
  have hR : 0 < R := by linarith
  have hp₀ := (Fact.out : p.Prime).pos
  have hprime := prime_at_lower hp
  have hf := fine_theta_le Proofs.cubeMinkowski_holds L6 a.B a.valid.1 a.valid.2
    heR he.2.1 hp₀ hprime hl
  have ht := short_theta_le L6 a.B a.valid.1 a.valid.2 hR (hr.trans he.2.1)
  let P : ℝ := (2 : ℝ)^(4*h a.n)
  have hP : 0 < P := by dsimp [P]; positivity
  have hv := Superlattice.ForcedTerm.covolume_div_prime_le a.B heR hp₀ hprime
  have hv' : covolume a.B / (p : ℝ) ≤ (ell : ℝ)^a.n / P := by
    apply hv.trans
    apply div_le_div_of_nonneg_right _ hP.le
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hpow : (ell : ℝ)^a.n ≤ 4^a.n * R^a.n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ heR.le (by linarith) _
  have hterm : (p : ℝ)⁻¹ * Analysis.theta a.B R ≤ 65536 / P := by
    calc
      _ ≤ (p : ℝ)⁻¹ * (covolume a.B / R^a.n) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (covolume a.B / (p : ℝ)) / R^a.n := by ring
      _ ≤ ((ell : ℝ)^a.n / P) / R^a.n :=
        div_le_div_of_nonneg_right hv' (by positivity)
      _ ≤ (4^a.n * R^a.n / P) / R^a.n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hpow hP.le) (by positivity)
      _ = (4 : ℝ)^a.n / P := by field_simp
      _ ≤ (4 : ℝ)^8 / P :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hP.le
      _ = _ := by norm_num
  have hm := expected_sinc_mass_le_real (p := p) L6 a.valid.1 a.B a.valid.2 R hR
  have hid := Superlattice.expectedDualMass_toReal (p := p) a.B a.valid.2
    (fun y => ENNReal.ofReal (Analysis.sincWeight R ((WithLp.linearEquiv 2 ℝ (Fin a.n → ℝ)) y)))
    (by rw [Superlattice.nonzeroMass_sinc_eq_thetaENNReal a.B a.valid.2]
        exact Analysis.thetaENNReal_ne_top L6 a.B a.valid.2 R hR)
  rw [hid] at hm
  change _ ≤ 65537 / P
  exact hm.trans ((add_le_add hterm hf).trans_eq (by dsimp [P]; ring))

private theorem ideal_side_bad_le (L6 : Literature.BoxPeriodization) (a : Input)
    {p : ℕ} (prime : p.Prime) (hp : PrimeAt a (chosenScale a.B a.valid) p)
    (hn : a.n ≤ 8) :
    let R := (side a.n (chosenScale a.B a.valid) : ℝ)
    (idealIndex (p^a.n-1)).toOuterMeasure
      {x | 1 / (2 : ℝ)^h a.n < sampledTheta a.B p R
        (fun i => (digit p (x+1) i.val : ZMod p))} ≤ 1/36 := by
  let R := (side a.n (chosenScale a.B a.valid) : ℝ)
  let H : ℝ := 2^h a.n
  let : Fact p.Prime := ⟨prime⟩
  let : NeZero p := ⟨prime.ne_zero⟩
  let m := p^a.n-1
  have hm : 0 < m := Implementation.nonzeroVector_count_pos a.valid.1 prime.two_le
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let e := Implementation.nonzeroVectorEquiv a.n p
  let U := {u : GFH26a.V a.n p // u ≠ 0}
  let : Nonempty U := ⟨e ⟨0, hm⟩⟩
  let A : Set U := {u | 1/H ≤ sampledTheta a.B p R u.val}
  let μ := Grid.uniformPMF U
  have hcard : Fintype.card U = m := (Fintype.card_congr e.symm).trans (Fintype.card_fin m)
  suffices hμ : μ.toOuterMeasure A ≤ 1/36 by
    dsimp only
    rw [idealIndex_eq_map_fin hm, PMF.toOuterMeasure_map_apply]
    apply le_trans (b := (Grid.uniformPMF (Fin m)).toOuterMeasure (e ⁻¹' A))
    · apply (Grid.uniformPMF (Fin m)).toOuterMeasure.mono
      intro x hx
      change 1/H < sampledTheta a.B p R (fun i => (digit p (x.val+1) i.val : ZMod p)) at hx
      change 1/H ≤ sampledTheta a.B p R (e x).val
      convert hx.le using 2
      funext i
      exact Implementation.NonzeroVectorRuntime.nonzeroVector_coordinate x i
    · rw [← PMF.toOuterMeasure_map_apply, Grid.uniformPMF_map_equiv e]
      exact hμ
  apply measure_le_of_toReal_le _ _ (by norm_num)
  rw [pmf_event_probability]
  have hH : 0 < H := by dsimp [H]; positivity
  have hmark := markov (fun u : U => (μ u).toReal)
    (fun u => sampledTheta a.B p R u.val) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => sampledTheta_nonneg _ _ _ _) (show 0 < 1/H by positivity)
  have hweight (u : U) : (μ u).toReal = 1 / (m : ℝ) := by
    rw [show μ u = (Fintype.card U : ℝ≥0∞)⁻¹ from Grid.uniformPMF_apply U u,
      hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hmean : (∑ u : U, (μ u).toReal * sampledTheta a.B p R u.val) ≤ 65537/H^4 := by
    have h := sample_mean_side L6 a hp hn
    have hPow : (2 : ℝ)^(4*Algorithm.h a.n) = H^4 := by rw [mul_comm, pow_mul]
    dsimp only at h
    rw [hPow, ← nonzero_weighted_sum] at h
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : GFH26a.V a.n p)] at h
    simp only [ite_true, zero_mul, zero_add] at h
    simp_rw [hweight]
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro u _
    rw [ite_eq_right u.property]
  change (∑ u : U, if 1 / H ≤ sampledTheta a.B p R u.val then (μ u).toReal else 0) ≤ _
  apply hmark.trans
  calc
    _ ≤ (65537/H^4) / (1/H) := div_le_div_of_nonneg_right hmean (by positivity)
    _ = 65537/H^3 := by field_simp
    _ ≤ (65537 : ℝ) / 4096^3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (parameter_pow_ge a.n).2 3)
    _ ≤ (1/36 : ℝ≥0∞).toReal := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      norm_num

theorem gamma_side_bad_le (L6 : Literature.BoxPeriodization) (a : Input)
    {p : ℕ} (prime : p.Prime) (hp : PrimeAt a (chosenScale a.B a.valid) p)
    (hn : a.n ≤ 8) :
    let R := (side a.n (chosenScale a.B a.valid) : ℝ)
    (gamma a.B p).value.toOuterMeasure
      (okEvent {g | 1 / (2 : ℝ)^h a.n < sampledTheta a.B p R (fun i => (g.u i : ZMod p))}) ≤ 1/36 :=
  (drawn_event_le _ _ _ (Implementation.nonzeroVector_count_pos a.valid.1 prime.two_le) _ _).trans
    (ideal_side_bad_le L6 a prime hp hn)

private theorem h_large {n : ℕ} (hn : 1 ≤ n) : (131072 : ℝ) ≤ (2 : ℝ)^h n := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hq : (4 : ℝ) ≤ Q n := by exact_mod_cast Q_ge_four n
  calc
    _ ≤ (4 : ℝ) * 3^10 := by norm_num
    _ ≤ (Q n : ℝ) * ((n : ℝ) + 2)^10 :=
      mul_le_mul hq (pow_le_pow_left₀ (by norm_num) hn' 10) (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast parameter_le_two_pow_h n

private theorem box_loss_le (L6 : Literature.BoxPeriodization) {n : ℕ} (hn : 1 ≤ n)
    (d : GridData n) (hd : Admissible d) (v : Vec n)
    (hθ : Analysis.theta d.gamma.basis (side n d.ell) ≤ 1/(2 : ℝ)^h n) :
    let w := side n d.ell
    (gridShiftLaw d.gamma.basis hd.2.2.1 d.delta hd.2.1 hd.2.2.2.1).toOuterMeasure
      {c | (boxCount d.gamma.basis d.delta v w c : ℝ) <
        (w : ℝ)^n / covolume d.gamma.basis / 2} ≤ 1/32768 := by
  let w := side n d.ell
  let F := Grid.GridQuotient d.gamma.basis d.delta
  let : Finite F := Grid.finite_gridQuotient _ hd.2.2.1 _ hd.2.1 hd.2.2.2.1
  let : Fintype F := Fintype.ofFinite F
  let μ := Grid.uniformPMF F
  let M := (w : ℝ)^n / covolume d.gamma.basis
  have hw : 0 < w := lt_of_lt_of_le (by linarith [hd.1] : 0 < d.ell/4) (side_bounds hn hd.1).1
  have hM : 0 < M := div_pos (pow_pos (by exact_mod_cast hw) _) (covolume_pos hd.2.2.1)
  let X := fun c : F => ((boxCount d.gamma.basis d.delta v w c : ℝ) - M)^2
  let A : Set F := {c | (boxCount d.gamma.basis d.delta v w c : ℝ) < M/2}
  let D : Set F := {c | M^2/4 ≤ X c}
  have hAD : A ⊆ D := by
    intro c hc
    change (boxCount _ _ v w c : ℝ) < M/2 at hc
    change M^2/4 ≤ ((boxCount _ _ v w c : ℝ)-M)^2
    have hh : M/2 ≤ M - (boxCount d.gamma.basis d.delta v w c : ℝ) := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ M/2) hh 2]
  change μ.toOuterMeasure A ≤ _
  apply (μ.toOuterMeasure.mono hAD).trans
  apply measure_le_of_toReal_le _ _ (by norm_num)
  rw [pmf_event_probability]
  have hmark := markov (fun c => (μ c).toReal) X (fun _ => ENNReal.toReal_nonneg)
    (fun _ => sq_nonneg _) (show 0 < M^2/4 by positivity)
  obtain ⟨m, hm⟩ := side_aligned hn hd
  have hv := pmf_boxCount_variance L6 d.gamma.basis hd.2.2.1 hd.2.1 hd.2.2.2.1 v m hm hw
  change (∑ c : F, (μ c).toReal * X c) = Analysis.theta d.gamma.basis w * M^2 at hv
  apply hmark.trans
  rw [hv]
  calc
    _ = 4 * Analysis.theta d.gamma.basis w := by field_simp
    _ ≤ 4 * (1 / (2 : ℝ)^h n) := mul_le_mul_of_nonneg_left hθ (by norm_num)
    _ ≤ 4 * (1 / (131072 : ℝ)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (h_large hn)) (by norm_num)
    _ ≤ (1/32768 : ℝ≥0∞).toReal := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      norm_num

theorem midpoint_small_le (L6 : Literature.BoxPeriodization) (a : Input) (hn : a.n ≤ 8)
    (d : GridData a.n) (hd : Admissible d) (he : d.ell = chosenScale a.B a.valid)
    (hθ : Analysis.theta d.gamma.basis (side a.n d.ell) ≤ 1/(2 : ℝ)^h a.n) :
    (gridShiftLaw d.gamma.basis hd.2.2.1 d.delta hd.2.1 hd.2.2.2.1).toOuterMeasure
      {c | (targetCount d.gamma.basis d.delta d.ell (target a.B a.valid) c : ℝ) <
        (d.ell : ℝ)^a.n / (4 * covolume d.gamma.basis)} ≤ 1/36 := by
  let v := target a.B a.valid
  let w := side a.n d.ell
  let M := (w : ℝ)^a.n / covolume d.gamma.basis
  let center := fun (b : Fin a.n → Bool) i => 2*cornerLower d.ell w v b i + w
  let A := fun b => {c | (boxCount d.gamma.basis d.delta (center b) w c : ℝ) < M/2}
  let μ := gridShiftLaw d.gamma.basis hd.2.2.1 d.delta hd.2.1 hd.2.2.2.1
  have hv : ∀ i, |v i| ≤ (1 + slack a.n) * d.ell := fun i => he ▸ target_coord a i
  have hsub : {c | (targetCount d.gamma.basis d.delta d.ell v c : ℝ) <
      (d.ell : ℝ)^a.n / (4 * covolume d.gamma.basis)} ⊆ ⋃ b, A b := by
    intro c hc
    by_contra h
    have hl (b : Fin a.n → Bool) : M/2 ≤ (boxCount d.gamma.basis d.delta (center b) w c : ℝ) :=
      le_of_not_gt (fun hb => h (Set.mem_iUnion.mpr ⟨b,hb⟩))
    have hsum := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hl b)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at hsum
    have hj : (∑ b : Fin a.n → Bool, (boxCount d.gamma.basis d.delta (center b) w c : ℝ)) ≤
        targetCount d.gamma.basis d.delta d.ell v c := by
      exact_mod_cast cornerCount_sum_le hd.2.1 hd.1 a.valid.1 v hv d.gamma.basis c
    have hvol := div_le_div_of_nonneg_right (corner_volume a.valid.1 hd.1)
      (covolume_pos hd.2.2.1).le
    have hv' : (3/4 : ℝ) * ((d.ell : ℝ)^a.n / covolume d.gamma.basis) ≤ (2 : ℝ)^a.n * M := by
      unfold M w
      simpa only [mul_div_assoc] using hvol
    have hell : 0 < (d.ell : ℝ) := by exact_mod_cast hd.1
    have hnonneg : 0 ≤ (d.ell : ℝ)^a.n / covolume d.gamma.basis :=
      div_nonneg (pow_nonneg hell.le _) (covolume_nonneg _)
    change (targetCount d.gamma.basis d.delta d.ell v c : ℝ) <
      (d.ell : ℝ)^a.n / (4 * covolume d.gamma.basis) at hc
    rw [show (d.ell : ℝ)^a.n / (4 * covolume d.gamma.basis) =
      ((d.ell : ℝ)^a.n / covolume d.gamma.basis) / 4 by ring] at hc
    linarith [hsum.trans hj]
  calc
    _ ≤ μ.toOuterMeasure (⋃ b, A b) := μ.toOuterMeasure.mono hsub
    _ ≤ ∑ b, μ.toOuterMeasure (A b) :=
      MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure A
    _ ≤ ∑ _b : Fin a.n → Bool, (1/32768 : ℝ≥0∞) :=
      Finset.sum_le_sum (fun b _ => box_loss_le L6 a.valid.1 d hd (center b) hθ)
    _ = (2 : ℝ≥0∞)^a.n * (1/32768) := by
      simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    _ ≤ (2 : ℝ≥0∞)^8 * (1/32768) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    _ ≤ _ := by
      have h := ENNReal.ofReal_le_ofReal (show (2 : ℝ)^8 * (1/32768) ≤ 1/36 by norm_num)
      simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)^8),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32768),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 36), ENNReal.ofReal_one] using h

end LinftySVP.Layered.Main.MidpointSmall
