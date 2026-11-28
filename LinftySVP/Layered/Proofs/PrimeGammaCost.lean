import LinftySVP.Layered.Proofs.PhaseCostBasic

/-! Operation bounds for the two bounded samplers at the start of a trial. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Structured Model PhaseCosts Preprocessing.ClosureB07Polynomial

private theorem test_draws_ops {m s F U : ℕ} (hu : (uniform m s).OpsLe U)
    (test : ℕ → Bool) (r : ℕ) : (testDraws m s F test r).OpsLe (r*(U+F)) := by
  induction r with
  | zero => simpa only [testDraws, Nat.zero_mul] using pure_ops (Except.ok true : Answer Bool)
  | succ r ih =>
    rw [testDraws, Nat.succ_mul]
    apply ops_mono (andThen_ops hu (J := F+r*(U+F)) ?_) (by omega)
    intro b _
    apply Comp.opsLe_pay
    split
    · exact ih
    · exact ops_mono (pure_ops _) (Nat.zero_le _)

private theorem prime_test_ops {n S p r U : ℕ}
    (hu : (uniform (p-1) (attempts n S)).OpsLe U) :
    (primeTest n S p r).OpsLe (2+r*(U+overhead n S)) := by
  unfold primeTest
  split
  · exact ops_mono (costed_ops _ _) (by omega)
  split
  · exact ops_mono (costed_ops _ _) (by omega)
  · exact ops_mono (test_draws_ops hu _ r) (Nat.le_add_left ..)

private theorem prime_loop_ops (n S Y r T b : ℕ) (hY : 2*Y+1 ≤ 2^b) :
    let U := drawCost (attempts n S) b
    let F := overhead n S
    (primeLoop n S Y r T).OpsLe (1+T*(U+(2+r*(U+F))+F)) := by
  let U := drawCost (attempts n S) b
  let F := overhead n S
  let P := 2+r*(U+F)
  change (primeLoop n S Y r T).OpsLe (1+T*(U+P+F))
  have cand : (uniform (Y+1) (attempts n S)).OpsLe U :=
    uniform_ops ((show Y+1 ≤ 2*Y+1 by omega).trans hY)
  induction T with
  | zero => simpa only [primeLoop, Nat.zero_mul, Nat.add_zero] using
      costed_ops 1 (Except.error .prime : Answer ℕ)
  | succ T ih =>
    rw [primeLoop, Nat.succ_mul]
    apply ops_mono (andThen_ops cand (J := P+(F+(1+T*(U+P+F)))) ?_) (by omega)
    intro a ha
    have ha' := uniform_lt ha
    have base : (uniform (Y+a-1) (attempts n S)).OpsLe U :=
      uniform_ops ((show Y+a-1 ≤ 2*Y+1 by omega).trans hY)
    apply andThen_ops (prime_test_ops (r := r) base)
    intro passed _
    apply Comp.opsLe_pay
    split
    · exact ops_mono (pure_ops _) (Nat.zero_le _)
    · exact ih

private theorem search_endpoint (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1) :
    2 * primeSearchLower a.B ell + 1 ≤ 2^(payloadBits a) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
  apply (primeCandidate_bit_bound a.B ell _ le_rfl).trans
  have h := primeTarget_candidate_encoding a.B a.valid.1 ell he
  unfold payloadBits primeBits hMajor
  exact by omega

private def searchTrialsBound (a : Input) : ℕ :=
  ((a.n+hMajor a.n+12)*(payloadBits a+1))^2

private theorem search_trials_le (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1) :
    primeTrials a.n (primeSearchLower a.B ell) ≤ searchTrialsBound a := by
  unfold primeTrials searchTrialsBound
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul
  · have h := h_polynomial a.n
    unfold hMajor
    omega
  · apply Nat.add_le_add_right
    exact Nat.size_le.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (search_endpoint a ell he))

private theorem trials_poly : Poly Input.X searchTrialsBound := by
  exact ((((dim_poly.add Input.positive h_major_poly).add Input.positive (Poly.constant 12)).mul
    (payload_poly.add Input.positive (Poly.constant 1))).pow 2)

theorem primeCost_holds : ForReductions fun r => PhaseCost r .prime := by
  intro r _
  let U := fun a => drawCost (attempts a.n a.S) (payloadBits a)
  let F := fun (a : Input) => overhead a.n a.S
  let R := fun a => a.n+12+searchTrialsBound a
  have hU : Poly Input.X U := draw_poly payload_poly
  have hR : Poly Input.X R :=
    (dim_poly.add Input.positive (Poly.constant 12)).add Input.positive trials_poly
  have hP := (Poly.constant 2).add Input.positive (hR.mul (hU.add Input.positive fee_poly))
  have all := (Poly.constant 1).add Input.positive
    (trials_poly.mul ((hU.add Input.positive hP).add Input.positive fee_poly))
  obtain ⟨C,k,h⟩ := Exp.ofPoly (n := Input.n) all
  refine ⟨C,k,?_⟩
  intro a ell he j hj reached
  cases j <;> try cases hj
  rename_i v
  change v = ell at reached
  subst v
  let Y := primeSearchLower a.B ell
  let T := primeTrials a.n Y
  have ht : T ≤ searchTrialsBound a := search_trials_le a ell he
  have hr : mrRounds a.n T ≤ R a := by
    unfold mrRounds R
    exact Nat.add_le_add_left ((Nat.size_le.mpr Nat.lt_two_pow_self).trans ht) _
  have ops := prime_loop_ops a.n a.S Y (mrRounds a.n T) T (payloadBits a) (search_endpoint a ell he)
  change (primeSearch a.B ell).OpsLe _
  refine ops_mono ops (?_ : 1+T*(U a+(2+mrRounds a.n T*(U a+F a))+F a) ≤ _)
  exact (Nat.add_le_add_left (Nat.mul_le_mul ht
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_right (U a+F a) hr) 2) (U a)) (F a))) 1).trans (h a)

theorem gammaCost_holds : ForReductions fun r => PhaseCost r .gamma := by
  intro r _
  have all := (draw_poly (payload_poly.mul dim_poly)).add Input.positive fee_poly
  obtain ⟨C,k,h⟩ := Exp.ofPoly (n := Input.n) all
  refine ⟨C,k,?_⟩
  intro a ell he j hj reached
  cases j <;> try cases hj
  rename_i p
  have hp := prime_bits a he (show PrimeAt a ell p from reached)
  have bound : p^a.n-1 ≤ 2^(payloadBits a*a.n) := by
    refine (Nat.sub_le _ _).trans (pow_le_two_pow_mul ?_ _)
    exact (Nat.size_le.mp (hp.trans (by unfold payloadBits; omega))).le
  change (gamma a.B p).OpsLe _
  exact ops_mono (andThen_ops (uniform_ops bound) (fun _ _ => costed_ops _ _)) (h a)

end LinftySVP.Layered.Main
