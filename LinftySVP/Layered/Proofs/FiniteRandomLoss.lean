import LinftySVP.Layered.Proofs.StopProbability
import LinftySVP.Layered.Proofs.LeafProposalBound

/-! Bound the number of reached samplers, including random bases and the
samplers before a resource guard interrupts the computation. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Model LossProbability StopProbability LeafProposalBound
open FasterSVP.GDD26 (encRat)
open scoped Classical ENNReal

set_option maxHeartbeats 1300000
set_option Elab.async false

namespace FiniteRandomLoss
open private uniform_value_fin from LinftySVP.Layered.Proofs.LossProbability
open private period_pos from LinftySVP.Layered.Proofs.QuotientUniform

private def risk {α : Type} (c : Comp (Answer α)) :=
  c.value.toOuterMeasure (errorEvent α .random)

private def rate (s : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹)^s

private theorem no_risk {α : Type} {c : Comp (Answer α)} (h : avoids c .random) : risk c = 0 :=
  measure_eq_zero (fun _ hs he => h ((Set.mem_singleton_iff.mp he) ▸ hs))

@[simp] private theorem risk_pay {α : Type} (c : Comp (Answer α)) (fee : ℕ) :
    risk (Comp.pay fee c) = risk c := by simp [risk]

private theorem andThen_le {α β : Type} {c : Comp (Answer α)} {f : α → Comp (Answer β)}
    (a b : ℝ≥0∞) (hc : risk c ≤ a)
    (hf : ∀ x, Except.ok x ∈ c.value.support → risk (f x) ≤ b) :
    risk (andThen c f) ≤ a + b := by
  unfold risk andThen
  refine measure_le_add_of_comp_bind _ _ _ _ a b hc ?_
  rintro (i | x) hx he
  · have hne : i ≠ .random := fun h => he (by simp [errorEvent, h])
    simpa [errorEvent, PMF.toOuterMeasure_pure_apply, hne] using (zero_le b)
  · exact hf x hx

private theorem keep_budget {α β : Type} {c : Comp (Answer α)} {f : α → Comp (Answer β)}
    (a : ℝ≥0∞) (hc : risk c ≤ a)
    (hf : ∀ x, Except.ok x ∈ c.value.support → avoids (f x) .random) :
    risk (andThen c f) ≤ a := by
  simpa using andThen_le a 0 hc (fun x hx => (no_risk (hf x hx)).le)

private theorem uniform_le (m s : ℕ) (hm : 0 < m) : risk (uniform m s) ≤ rate s := by
  rw [risk, uniform_value_fin _ _ hm, PMF.toOuterMeasure_map_apply]
  have he : (fun o : Option (Fin m) => match o with
      | none => Except.error Stop.random
      | some b => Except.ok b.val) ⁻¹' errorEvent ℕ .random = {none} := by
    ext o
    cases o <;> simp [errorEvent]
  convert_to (Random.boundedUniform m s).toOuterMeasure {none} ≤ rate s
  · exact congrArg (Random.boundedUniform m s).toOuterMeasure he
  rw [PMF.toOuterMeasure_apply_singleton]
  apply (ENNReal.toReal_le_toReal ((Random.boundedUniform m s).apply_ne_top none)
    (by unfold rate; finiteness)).mp
  simpa [rate, ENNReal.toReal_pow, ENNReal.toReal_inv] using Random.boundedUniform_failure m s hm

private theorem bernoulli_le (q : ℚ) (s : ℕ) : risk (bernoulli q s) ≤ rate s :=
  keep_budget _ (uniform_le _ _ q.den_pos) (fun _ _ => avoids_costed _ (by simp))

private theorem shift_le {n : ℕ} (S : ℕ) (d : GridData n) :
    risk (shift S d) ≤ rate (attempts n S) :=
  keep_budget _ (uniform_le _ _ (pow_pos (period_pos d) n)) (fun _ _ => avoids_costed _ (by simp))

private theorem root_le {n : ℕ} (B : RationalBasis n) (g : Gamma n) (ell : ℚ) :
    risk (root B g ell) ≤ rate (attempts n (inputSize B)) :=
  keep_budget _ (shift_le _ _) (fun _ _ => avoids_costed _ (by simp))

private theorem gamma_le {n : ℕ} (B : RationalBasis n) (p : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    risk (gamma B p) ≤ rate (attempts n (inputSize B)) := by
  have hPow : 1 < p^n := one_lt_pow₀ (by omega) (by omega)
  exact keep_budget _ (uniform_le _ _ (by omega : 0 < p^n-1))
    (fun _ _ => avoids_costed _ (by simp))

private theorem testDraws_le (m s fee : ℕ) (hm : 0 < m) (test : ℕ → Bool) (r : ℕ) :
    risk (testDraws m s fee test r) ≤ r * rate s := by
  induction r with
  | zero => simp [testDraws, no_risk (avoids_pure (by simp : (.ok true : Answer Bool) ≠ .error .random))]
  | succ r ih =>
    rw [testDraws, Nat.cast_succ, add_mul, one_mul, add_comm]
    apply andThen_le _ _ (uniform_le _ _ hm)
    intro b _
    rw [risk_pay]
    split
    · exact ih
    · rw [no_risk (avoids_pure (by simp))]
      positivity

private theorem primeTest_le (n S p r : ℕ) :
    risk (primeTest n S p r) ≤ r * rate (attempts n S) := by
  unfold primeTest
  split_ifs
  · rw [no_risk (avoids_costed _ (by simp))]
    positivity
  · rw [no_risk (avoids_costed _ (by simp))]
    positivity
  · exact testDraws_le _ _ _ (by omega) _ _

private theorem primeLoop_le (n S Y r t : ℕ) :
    risk (primeLoop n S Y r t) ≤ (↑(t*(r+1)) : ℝ≥0∞) * rate (attempts n S) := by
  let e := rate (attempts n S)
  induction t with
  | zero =>
    rw [primeLoop, no_risk (avoids_costed _ (by simp))]
    positivity
  | succ t ih =>
    rw [primeLoop]
    calc
      _ ≤ e + (r * e + ↑(t*(r+1)) * e) := by
        apply andThen_le _ _ (uniform_le _ _ (Nat.succ_pos Y))
        intro a _
        apply andThen_le _ _ (primeTest_le _ _ _ _)
        intro pass _
        rw [risk_pay]
        cases pass
        · exact ih
        · rw [ite_eq_left rfl, no_risk (avoids_pure (by simp))]
          positivity
      _ = _ := by push_cast; ring

private theorem leafStep_le {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) (xs : List (Vec n))
    (he : 0 < d.ell) (hd : 0 < d.delta) :
    risk (leafStep S d c xs) ≤ 2 * rate (attempts n S) := by
  let R := rationalWidth n d.ell (treeDepth n)
  let b := ⌈(R + fmax n d.ell) / d.delta⌉
  have hR : 0 < R := leaf_width_pos he _
  have hF : 0 ≤ fmax n d.ell := by unfold fmax fmaxWith; positivity
  have hb : 0 < b := by
    have h := Int.le_ceil ((R + fmax n d.ell)/d.delta)
    have hp := div_pos (add_pos_of_pos_of_nonneg hR hF) hd
    exact_mod_cast hp.trans_le h
  have hm : 0 < (2*b).toNat^n := pow_pos (by omega) n
  rw [two_mul]
  unfold leafStep
  apply andThen_le _ _ (uniform_le _ _ hm)
  intro a _
  rw [risk_pay]
  split
  · apply keep_budget _ (bernoulli_le _ _)
    intro keep _
    apply avoids_costed
    split
    · exact append_ne_error _ _ _ (by decide)
    · simp
  · rw [no_risk (avoids_pure (by simp))]
    positivity

private theorem leaf_le {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n)
    (hn : 1 ≤ n) (he : 0 < d.ell) (hd : 0 < d.delta) :
    risk (leaf S d c) ≤ ↑(6*N n) * rate (attempts n S) := by
  let e := rate (attempts n S)
  let loop : ℕ → Comp (Answer (List (Vec n))) := Nat.rec (costed 3 (.ok []))
    (fun _ acc => andThen acc (leafStep S d c))
  have h (t : ℕ) : risk (loop t) ≤ (t : ℝ≥0∞)*(2*e) := by
    induction t with
    | zero =>
      change risk (costed 3 (.ok ([] : List (Vec n)))) ≤ _
      rw [no_risk (avoids_costed _ (by simp))]
      positivity
    | succ t ih =>
      change risk (andThen (loop t) (leafStep S d c)) ≤ _
      rw [Nat.cast_succ, add_mul, one_mul]
      exact andThen_le _ _ ih (fun xs _ => leafStep_le S d c xs he hd)
  have hp : risk (leaf S d c) = risk (loop ⌈proposals d⌉₊) := by
    simp only [risk, leaf, value_mapC, PMF.toOuterMeasure_map_apply]
    congr 1
    ext x
    cases x <;> simp [Except.map, errorEvent]
  rw [hp]
  calc
    _ ≤ ↑⌈proposals d⌉₊ * (2*e) := h _
    _ ≤ ↑(3*N n) * (2*e) := by exact mul_le_mul_of_nonneg_right (by exact_mod_cast proposals_le d hn he) (zero_le)
    _ = _ := by push_cast; ring

private theorem mergeScan_le {n : ℕ} (S : ℕ) (R r : ℚ) (ps : List (Vec n × Vec n))
    (left : ℕ) (xs : List (Vec n)) :
    risk (mergeScan S R r ps left xs) ≤ left * rate (attempts n S) := by
  let e := rate (attempts n S)
  induction ps generalizing left xs with
  | nil =>
    change risk (costed 3 (.ok xs.reverse)) ≤ _
    rw [no_risk (avoids_costed _ (by simp))]
    positivity
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [mergeScan, mergeScanWith]
    by_cases hg : overhead n S ≤ left
    · rw [guardWork_def, ite_eq_left hg]
      dsimp only
      rw [risk_pay]
      split
      · have hrest : left - overhead n S + 1 ≤ left := by
          have hp : 0 < overhead n S := Implementation.ClosureThreshold.price_pos n S
          omega
        calc
          _ ≤ e + ↑(left-overhead n S) * e := by
            apply andThen_le _ _ (bernoulli_le _ _)
            intro keep _
            cases ha : (if keep then appendBelow (Lcap n) xs (x-y) else .ok xs) with
            | error i =>
              have hn : i ≠ .random := by
                rintro rfl
                split at ha
                · exact append_ne_error _ _ _ (by decide) ha
                · cases ha
              rw [no_risk (avoids_pure (by simp [hn]))]
              positivity
            | ok ys => exact ih _ _
          _ ≤ _ := by
            have hsum : e + ↑(left-overhead n S) * e = (↑(left-overhead n S+1) : ℝ≥0∞) * e := by
              push_cast
              ring
            rw [hsum]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrest) (zero_le)
      · exact (ih _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le left _) (zero_le))
    · rw [guardWork_def, ite_eq_right hg]
      dsimp only
      rw [no_risk (avoids_costed _ (by simp))]
      positivity

private theorem merge_le {n : ℕ} (S : ℕ) (d : GridData n) (j : ℕ) (xs ys : List (Vec n)) :
    risk (merge S d j xs ys) ≤ Wcap n S * rate (attempts n S) := by
  unfold merge reserved
  dsimp only
  rw [guardWork_def]
  split_ifs
  · rw [risk_pay]
    apply (mergeScan_le ..).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (Wcap n S) _) (zero_le)
  · rw [no_risk (avoids_costed _ (by simp))]
    positivity

private def nodeCalls (n S : ℕ) := Wcap n S + 6*N n + 1

private theorem build_le {n : ℕ} (S : ℕ) (d : GridData n) (j : ℕ) (c : Vec n)
    (hn : 1 ≤ n) (he : 0 < d.ell) (hd : 0 < d.delta) :
    risk (build S d j c) ≤ ↑((2^(j+1)-1)*nodeCalls n S) * rate (attempts n S) := by
  let e := rate (attempts n S)
  induction j generalizing c with
  | zero =>
    rw [build, risk_pay]
    apply (leaf_le S d c hn he hd).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 6*N n ≤
      (2^(0+1)-1)*nodeCalls n S by simp [nodeCalls]; omega)) (zero_le)
  | succ j ih =>
    rw [build, risk_pay]
    let H : ℝ≥0∞ := ↑((2^(j+1)-1)*nodeCalls n S)*e
    calc
      _ ≤ e + (H + (H + Wcap n S * e)) := by
        apply andThen_le _ _ (shift_le _ _)
        intro a _
        apply andThen_le _ _ (ih a)
        intro xs _
        apply andThen_le _ _ (ih _)
        intro ys _
        exact merge_le _ _ _ _ _
      _ ≤ (nodeCalls n S : ℝ≥0∞)*e + (H + H) := by
        have hN : (Wcap n S : ℝ≥0∞) + 1 ≤ (nodeCalls n S : ℝ≥0∞) := by
          exact_mod_cast (show Wcap n S + 1 ≤ nodeCalls n S by unfold nodeCalls; omega)
        calc
          _ = (Wcap n S + 1) * e + (H + H) := by ring
          _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hN (zero_le)) _
      _ = _ := by
        have hp : 2^(j+1+1)-1 = 1+2*(2^(j+1)-1) := by
          have := Nat.two_pow_pos (j+1)
          rw [pow_succ]
          omega
        rw [hp]
        dsimp only [H]
        push_cast
        ring

/-- The prime loop is polynomial in the input, whereas the fixed call
allowance already contains a larger polynomial through the work cap. -/
private theorem primeCalls_le {n : ℕ} (B : RationalBasis n) (hb : ValidInput B)
    (ell : ℚ) (he : ell ∈ scaleGrid B hb.1) :
    let T := primeTrials n (primeSearchLower B ell)
    T * (mrRounds n T + 1) ≤ Wcap n (inputSize B) := by
  let S := inputSize B
  let z := n+S+1
  let Y := primeSearchLower B ell
  let b := addressBits (2*Y) + 1
  let a := n + h n + 12
  let T := primeTrials n Y
  have hz : 1 ≤ z := by dsimp [z]; omega
  have hn : n ≤ z := by dsimp [z]; omega
  have hn1 : n+1 ≤ z := by dsimp [z]; omega
  have hs : S ≤ z := by dsimp [z]; omega
  have hs1 : S+1 ≤ z := by dsimp [z]; omega
  have hmono {i j : ℕ} (h : i ≤ j) : z^i ≤ z^j := Nat.pow_le_pow_right hz h
  have hp (i : ℕ) : 1 ≤ z^i := Nat.one_le_pow _ _ hz
  have hh : h n ≤ 100000*z^6 :=
    (TrustedPrimeHeight.h_bound n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1 _))
  have ha : a ≤ 10^6*z^6 := by
    dsimp [a]
    have hz6 : z ≤ z^6 := by simpa using (hmono (show 1 ≤ 6 by decide))
    norm_num
    omega
  have hdet : determinantEncodingBound B ≤ 12*z^2 := by
    have hnn := Nat.mul_le_mul hn hn
    have hns := Nat.mul_le_mul hn hs
    have hns1 := Nat.mul_le_mul hn hs1
    unfold determinantEncodingBound
    change 2*(n*n+n*S)+4*(n*(S+1)+1)+3 ≤ _
    nlinarith [hp 2]
  have hel : (encRat ell).length ≤ 1400*z^10 := by
    apply (scaleGrid_encoding_polynomial B hb.1 ell he).trans
    have hs4 := Nat.pow_le_pow_left hs 4
    have hz4 := hmono (show 4 ≤ 10 by decide)
    have hz1 : z ≤ z^10 := by simpa using (hmono (show 1 ≤ 10 by decide))
    have hn3 := Nat.pow_le_pow_left hn 3
    have h16 : 4*n^3+12 ≤ 16*z^3 := by nlinarith [hp 3]
    have hproduct : 54*z^7*(4*n^3+12) ≤ 864*z^10 := by
      calc
        _ ≤ 54*z^7*(16*z^3) := Nat.mul_le_mul_left _ h16
        _ = _ := by ring
    change 2*n+312*S^4+14+54*z^7*(4*n^3+12) ≤ _
    nlinarith [hp 10]
  let L := (encRat (primeTarget B ell)).length
  have hbval : b ≤ L+4 := by
    have hbval' : addressBits (2*Y) ≤ L+3 := by
      apply Nat.size_le.mpr
      calc
        2*Y ≤ 2*2^(L+1) := Nat.mul_le_mul_left _ (primeSearchLower_integer_bound B ell)
        _ < 4*2^(L+1) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
        _ = 2^(L+3) := by
          have heq := pow_add (2 : ℕ) (L+1) 2
          exact (Nat.mul_comm 4 (2^(L+1))).trans heq.symm
    dsimp [b]
    omega
  have hb : b ≤ 10^7*z^11 := by
    have hL : L ≤ determinantEncodingBound B + 19*n + n*(encRat ell).length + 36*h n + 21 :=
      primeTarget_encoding_le B ell
    have hnel : n * (encRat ell).length ≤ 1400*z^11 := by
      calc
        _ ≤ z*(1400*z^10) := Nat.mul_le_mul hn hel
        _ = _ := by ring
    have hz1 : z ≤ z^11 := by simpa using (hmono (show 1 ≤ 11 by decide))
    have hz2 := hmono (show 2 ≤ 11 by decide)
    have hz6 := hmono (show 6 ≤ 11 by decide)
    norm_num
    nlinarith [hp 11]
  have ht : T ≤ 10^26*z^34 := by
    change (a*b)^2 ≤ _
    calc
      _ ≤ ((10^6*z^6)*(10^7*z^11))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) _
      _ = _ := by ring
  have hl : n+13 ≤ T := by
    have hab : n+13 ≤ a*b := by
      have ha0 : n+13 ≤ a := by dsimp [a]; have := h_ge_two n; omega
      have hb0 : 1 ≤ b := by dsimp [b]; omega
      exact ha0.trans (Nat.le_mul_of_pos_right _ hb0)
    exact hab.trans (by change a*b ≤ (a*b)^2; nlinarith)
  have hr : mrRounds n T+1 ≤ 2*T := by
    have hbits : addressBits T ≤ T := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold mrRounds
    omega
  have hprice : 10^60*z^128 ≤ Wcap n S := by
    change _ ≤ Implementation.ClosureThreshold.Wmax n S
    rw [Implementation.ClosureThreshold.Wmax_eq]
    change 10^60*z^128 ≤ (3^n*2^(8*h n))*(10^60*z^128)
    exact Nat.le_mul_of_pos_left _ (by positivity)
  change T*(mrRounds n T+1) ≤ Wcap n S
  calc
    _ ≤ (10^26*z^34)*(2*(10^26*z^34)) := Nat.mul_le_mul ht (hr.trans (Nat.mul_le_mul_left _ ht))
    _ = (2*10^52)*z^68 := by
      have h (t : ℕ) : t*(2*t) = 2*t^2 := by ring
      have hpow : ((10:ℕ)^26*z^34)^2 = 10^52*z^68 :=
        (mul_pow _ _ _).trans (congrArg₂ (·*·) (pow_mul (10:ℕ) 26 2).symm (pow_mul z 34 2).symm)
      exact ((h (10^26*z^34)).trans (congrArg (fun x => 2*x) hpow)).trans
        (Nat.mul_assoc 2 (10^52) (z^68)).symm
    _ ≤ 10^60*z^128 := Nat.mul_le_mul (by norm_num : 2*10^52 ≤ 10^60) (hmono (by decide))
    _ ≤ _ := hprice

private theorem totalCalls_le {n : ℕ} (B : RationalBasis n) (hb : ValidInput B) (ell : ℚ)
    (he : ell ∈ scaleGrid B hb.1) :
    let T := primeTrials n (primeSearchLower B ell)
    T*(mrRounds n T+1) + 2 + 2*((2^(treeDepth n+1)-1)*nodeCalls n (inputSize B)) ≤
      Implementation.ClosureThreshold.calls n (inputSize B) := by
  let S := inputSize B
  let T := primeTrials n (primeSearchLower B ell)
  let M := Wcap n S + 3*N n*(n+1) + n+1
  have h6 : 6*N n ≤ 3*N n*(n+1) := by
    calc
      _ = (3*N n)*2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left (3*N n) (show 2 ≤ n+1 by have := hb.1; omega)
  have hM : Wcap n S + 2 ≤ M := by dsimp [M]; have := hb.1; omega
  have hNode : nodeCalls n S ≤ M := by dsimp [M,nodeCalls]; have := hb.1; omega
  have hq : 2*(2^(treeDepth n+1)-1) ≤ Q n := by
    rw [treeDepth_eq, Q, show computedDepth n+2 = computedDepth n+1+1 by omega, pow_succ]
    omega
  calc
    _ ≤ Wcap n S + 2 + Q n * M := by
      have h := primeCalls_le B hb ell he
      change T*(mrRounds n T+1) ≤ Wcap n S at h
      change T*(mrRounds n T+1)+2+2*((2^(treeDepth n+1)-1)*nodeCalls n S) ≤ _
      have hp := Nat.mul_le_mul hq hNode
      rw [Nat.mul_assoc] at hp
      omega
    _ ≤ (Q n+1)*M := by rw [Nat.add_mul,one_mul]; omega
    _ ≤ _ := by
      change (Q n+1)*M ≤ Implementation.ClosureThreshold.scaleAllowance S*(Q n+1)*M
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Implementation.ClosureThreshold.scaleAllowance_pos S)

private theorem trial_stop_le {α : Type} {n : ℕ} {B : RationalBasis n} {v : Vec n}
    {c : Comp (Answer α)} {f : Answer α → Comp (Candidate B × Visit n)}
    (b : Candidate B) (w : Visit n) (e₁ e₂ : ℝ≥0∞) (hc : risk c ≤ e₁)
    (herr : ∀ i, f (.error i) = stopVisit b w i)
    (hf : ∀ x, .ok x ∈ c.value.support →
      (f (.ok x)).value.toOuterMeasure (trialEvent B v .finiteRandom) ≤ e₂) :
    (c.bind f).value.toOuterMeasure (trialEvent B v .finiteRandom) ≤ e₁+e₂ := by
  refine measure_le_add_of_comp_bind _ _ _ _ e₁ e₂ hc ?_
  rintro (i | x) hx hr
  · have hi : i ≠ .random := fun h => hr (by simp [errorEvent,h])
    rw [herr]
    simp [stopVisit, trialEvent, badVisit, PMF.toOuterMeasure_pure_apply, hi]
  · exact hf x hx

private theorem atRoot_le {n : ℕ} {B : RationalBasis n} (v : Vec n) (b : Candidate B) (w : Visit n)
    (d : GridData n) (z : Vec n) (hn : 1 ≤ n) (he : 0 < d.ell) (hd : 0 < d.delta) :
    (trialAfterRoot b w d z).value.toOuterMeasure (trialEvent B v .finiteRandom) ≤
      ↑(2*((2^(treeDepth n+1)-1)*nodeCalls n (inputSize B))) *
        rate (attempts n (inputSize B)) := by
  let D : ℝ≥0∞ := ↑((2^(treeDepth n+1)-1)*nodeCalls n (inputSize B)) *
      rate (attempts n (inputSize B))
  let P := build (inputSize B) d (treeDepth n) z
  let w' := {w with rooted := some (d,z)}
  have h : risk P ≤ D := build_le _ _ _ _ hn he hd
  unfold trialAfterRoot
  calc
    _ ≤ D + (D+0) := by
      refine trial_stop_le (v := v) (c := P) b w' D (D+0) h (fun _ => rfl) ?_
      intro xs _
      dsimp only
      refine trial_stop_le (v := v) (c := P) b w' D 0 h (fun _ => rfl) ?_
      intro ys _
      dsimp only
      rw [value_mapC, PMF.toOuterMeasure_map_apply]
      exact (measure_eq_zero (fun r hr hh => terminal_stop d z xs ys b .random (by decide) r hr hh)).le
    _ = _ := by dsimp only [D]; push_cast; ring

private def drawsInTwo (n S : ℕ) : ℝ≥0∞ :=
  ↑(2*((2^(treeDepth n+1)-1)*nodeCalls n S)) * rate (attempts n S)

private theorem afterReduction_le {n : ℕ} {B : RationalBasis n} (v : Vec n) (b : Candidate B)
    (w : Visit n) (g : Gamma n) (hn : 1 ≤ n) (he : 0 < w.ell) (hp : 0 < g.p) :
    (trialAfterReduction b w g).value.toOuterMeasure (trialEvent B v .finiteRandom) ≤
      rate (attempts n (inputSize B)) + drawsInTwo n (inputSize B) := by
  unfold trialAfterReduction
  refine trial_stop_le (v := v) (c := root B g w.ell)
    b w _ _ (root_le B g w.ell) (fun _ => rfl) ?_
  rintro ⟨d,z⟩ hz
  obtain ⟨rfl,_⟩ := root_return hz
  exact atRoot_le v b w _ z hn he (Implementation.scheduledMesh_pos B g.p w.ell hn hp)

private theorem afterGamma_le {n : ℕ} {B : RationalBasis n} (v : Vec n) (red : Reduction)
    (b : Candidate B) (w : Visit n) (g : Gamma n) (hn : 1 ≤ n) (he : 0 < w.ell) (hp : 0 < g.p) :
    (trialAfterGamma red b w g).value.toOuterMeasure (trialEvent B v .finiteRandom) ≤
      rate (attempts n (inputSize B)) + drawsInTwo n (inputSize B) := by
  have hpre : risk (preprocess red (inputSize B) w.ell g) ≤ 0 :=
    (no_risk (preprocess_avoids red g w.ell (by decide : Stop.random ≠ .basis))).le
  unfold trialAfterGamma
  refine le_trans ?_ (zero_add (rate (attempts n (inputSize B)) + drawsInTwo n (inputSize B))).le
  refine trial_stop_le (v := v) (c := preprocess red (inputSize B) w.ell g)
    b w 0 _ hpre (fun _ => rfl) ?_
  intro g' hg'
  obtain ⟨A, _, rfl, _⟩ := reduced_return hg'
  exact afterReduction_le v b w _ hn he hp

private theorem passed_le {n : ℕ} {B : RationalBasis n} (v : Vec n) (red : Reduction)
    (b : Candidate B) (ell : ℚ) (p : ℕ) (hn : 1 ≤ n) (he : 0 < ell) (hp : 2 ≤ p) :
    (trialAfterPrime red b ell p).value.toOuterMeasure (trialEvent B v .finiteRandom) ≤
      rate (attempts n (inputSize B)) + (rate (attempts n (inputSize B)) + drawsInTwo n (inputSize B)) := by
  let w : Visit n := {ell := ell, tested := some p}
  unfold trialAfterPrime
  refine trial_stop_le (v := v) (c := gamma B p)
    b w _ _ (gamma_le B p hp hn) (fun _ => rfl) ?_
  intro g hg
  have htag := gamma_prime_tag hg
  exact afterGamma_le v red b _ g hn he (by omega)

private theorem search_bind_le {n : ℕ} {B : RationalBasis n} (v : Vec n) (best : Candidate B)
    (red : Reduction) (ell : ℚ) (c : Comp (Answer ℕ)) (l r : ℝ≥0∞) (hc : risk c ≤ l)
    (h : ∀ p, .ok p ∈ c.value.support →
      (trialAfterPrime red best ell p).value.toOuterMeasure (trialEvent B v .finiteRandom) ≤ r) :
    (c.bind (fun | .error e => stopVisit best {ell := ell} e
                 | .ok p => trialAfterPrime red best ell p)).value.toOuterMeasure
      (trialEvent B v .finiteRandom) ≤ l+r := by
  exact trial_stop_le (v := v)
    (f := fun | .error e => stopVisit best {ell := ell} e
              | .ok p => trialAfterPrime red best ell p)
    best {ell := ell} l r hc (fun _ => rfl) h

private theorem search_risk {n : ℕ} (B : RationalBasis n) (ell : ℚ) :
    let T := primeTrials n (primeSearchLower B ell)
    risk (primeSearch B ell) ≤ ↑(T*(mrRounds n T+1))*rate (attempts n (inputSize B)) := by
  unfold primeSearch
  exact primeLoop_le _ _ _ _ _

private theorem search_lower {n : ℕ} (B : RationalBasis n) (ell : ℚ) {p : ℕ}
    (h : .ok p ∈ (primeSearch B ell).value.support) : 2 ≤ p := by
  unfold primeSearch at h
  exact (primeSearchLower_ge_two B ell).trans (primeLoop_range _ _ _ _ _ p h).1

private theorem budget {n : ℕ} {B : RationalBasis n} (hb : ValidInput B) (ell : ℚ)
    (hs : ell ∈ scaleGrid B hb.1) :
    let S := inputSize B
    let T := primeTrials n (primeSearchLower B ell)
    (↑(T*(mrRounds n T+1)) : ℝ≥0∞)*rate (attempts n S) +
      (rate (attempts n S) + (rate (attempts n S) + drawsInTwo n S)) ≤ 1/18 := by
  dsimp only
  let S := inputSize B
  let T := primeTrials n (primeSearchLower B ell)
  let D := (2^(treeDepth n+1)-1)*nodeCalls n S
  let e := rate (attempts n S)
  change ↑(T*(mrRounds n T+1))*e + (e+(e+drawsInTwo n S)) ≤ _
  calc
    _ = ↑(T*(mrRounds n T+1)+2+2*D)*e := by unfold drawsInTwo; dsimp only [D,e]; push_cast; ring
    _ ≤ ↑(Implementation.ClosureThreshold.calls n S)*e :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (totalCalls_le B hb ell hs)) (zero_le)
    _ ≤ ((2 : ℝ≥0∞)⁻¹)^(n+20) := Implementation.ClosureThreshold.random_error n S
    _ ≤ (1/18 : ℝ≥0∞) := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_pow, ENNReal.toReal_inv, pow_add]
      have hn : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith

private theorem trial_le {n : ℕ} {B : RationalBasis n} (hb : ValidInput B)
    (ell : ℚ) (hs : ell ∈ scaleGrid B hb.1) (v : Vec n) (red : Reduction) (best : Candidate B) :
    (trial red ell best).value.toOuterMeasure (trialEvent B v .finiteRandom) ≤ 1/18 := by
  have he : 0 < ell := scaleGrid_positive B hb.1 hb.2 hs
  rw [trial_steps]
  exact (search_bind_le v best red ell (primeSearch B ell) _ _ (search_risk B ell)
    (fun p h => passed_le v red best ell p hb.1 he (search_lower B ell h))).trans (budget hb ell hs)

end FiniteRandomLoss

variable (image : Image)

theorem finiteRandomLoss_holds : ForReductions fun r => LossAt r .finiteRandom image.cutoff.value := by
  intro red _ a _
  apply basic_bad_le a.valid red .finiteRandom (1/18)
  exact fun best => FiniteRandomLoss.trial_le a.valid _ (chosenScale_spec a.B a.valid).1
    (target a.B a.valid) red best

end LinftySVP.Layered.Main
