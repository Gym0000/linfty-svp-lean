import LinftySVP.Layered.Impl.Prime.Return

namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Model

private theorem search_bits (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1) :
    (2*primeSearchLower a.B ell).size+1 ≤ 10^9*a.X^11 := by
  let x := a.X
  have x1 : 1 ≤ x := a.positive
  have n : a.n ≤ x := by dsimp [x,Input.X]; omega
  have s : a.S ≤ x := by dsimp [x,Input.X]; omega
  have det : determinantEncodingBound a.B ≤ 2*(x*x+x*x)+4*(x*(x+1)+1)+3 := by
    change 2*(a.n*a.n+a.n*a.S)+4*(a.n*(a.S+1)+1)+3 ≤ _; gcongr
  have cand : candidateEncodingBound a.B ≤ 2*x+312*x^4+14+54*x^7*(4*x^3+12) := by
    change 2*a.n+312*a.S^4+14+54*x^7*(4*a.n^3+12) ≤ _; gcongr
  have hHeight : h a.n ≤ 10^7*x^6 := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
  have target := primeTarget_encoding_le a.B ell
  have scale : (FasterSVP.GDD26.encRat ell).length ≤ candidateEncodingBound a.B := scaleGrid_encoding_polynomial a.B a.valid.1 ell he
  have bound := primeCandidate_bit_bound a.B ell _ le_rfl
  have b : (2*primeSearchLower a.B ell).size ≤ (FasterSVP.GDD26.encRat (primeTarget a.B ell)).length+3 :=
    (Nat.size_le.mpr ((Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _))).trans bound
  have term := Nat.mul_le_mul n (scale.trans cand)
  have h0 := Nat.one_le_pow 11 x x1
  have h₁ : x ≤ x^11 := Nat.le_self_pow (by decide) x
  have h₂ := Nat.pow_le_pow_right x1 (by decide : 2 ≤ 11)
  have h₅ := Nat.pow_le_pow_right x1 (by decide : 5 ≤ 11)
  have h₆ := Nat.pow_le_pow_right x1 (by decide : 6 ≤ 11)
  have h₈ := Nat.pow_le_pow_right x1 (by decide : 8 ≤ 11)
  change _ ≤ 10^9*x^11
  ring_nf at term det
  norm_num1; omega

private theorem trial_cap (n H b x : ℕ) (hx : 1 ≤ x) (hn : n ≤ x)
    (height : H ≤ 10^7*x^6) (width : b+1 ≤ 10^9*x^11) :
    ((n+H+12)*(b+1))^2 ≤ 10^33*x^34 := by
  have x6 : x ≤ x^6 := Nat.le_self_pow (by decide) x
  have first : n+H+12 ≤ 2*10^7*x^6 := by have := Nat.one_le_pow 6 x hx; omega
  calc _ ≤ ((2*10^7*x^6)*(10^9*x^11))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul first width) 2
       _ = 4*10^32*x^34 := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

private theorem one_trial (b r R x : ℕ) (hx : 1 ≤ x) (width : b+1 ≤ 10^9*x^11)
    (tries : r ≤ 10^7*x^6) (rounds : R ≤ 200*x) :
    SearchLimits.trialMax b r R + 3 ≤ 10^22*x^18 := by
  have x17 := Nat.one_le_pow 17 x hx
  have up := Nat.pow_le_pow_right hx (by decide : 11 ≤ 17)
  have prod : r*(b+1) ≤ 10^16*x^17 :=
    (Nat.mul_le_mul tries width).trans_eq (by ring)
  have sample : SearchLimits.sampleMax b r ≤ 10^18*x^17 := by
    unfold SearchLimits.sampleMax
    rw [Nat.mul_assoc 29]; norm_num1; omega
  have body : 1+(SearchLimits.sampleMax b r+(30*b+20+8))+3 ≤ 3*10^18*x^17 := by norm_num1; omega
  have tests : R*(1+(SearchLimits.sampleMax b r+(30*b+20+8))+3) ≤ 6*10^20*x^18 :=
    (Nat.mul_le_mul rounds body).trans_eq (by ring)
  have := Nat.pow_le_pow_right hx (by decide : 17 ≤ 18)
  unfold SearchLimits.trialMax SearchLimits.testMax
  norm_num1; omega

private theorem total_product (x : ℕ) : (10^33*x^34)*(10^22*x^18) = 10^55*x^52 := by ring

/-- The whole bounded random search, including both return formats, takes
fewer instructions than half the fixed polynomial fee. The bit count used
here is that of the actual interval. -/
theorem core_fee (a : Input) (ell : ℚ) (w : Window) (he : ell ∈ scaleGrid a.B a.valid.1)
    (fit : sized w a (Request.prime (a := a) ell).levels (Request.prime (a := a) ell).payload) :
    2*coreBound (SearchLimits.ofInput a ell w he fit) ≤ overhead a.n a.S := by
  let x := a.X
  let b := (2*primeSearchLower a.B ell).size
  let T := primeTrials a.n (primeSearchLower a.B ell)
  let R := mrRounds a.n T
  let r := attempts a.n a.S
  have pos : 1 ≤ x := a.positive
  have dim : a.n ≤ x := by dsimp [x,Input.X]; omega
  have wB : b+1 ≤ 10^9*x^11 := search_bits a ell he
  have hH : h a.n ≤ 10^7*x^6 := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
  have attemptsBound : r ≤ 10^7*x^6 := Implementation.ClosureThreshold.attempts_value a.n a.S
  have trials : T ≤ 10^33*x^34 := trial_cap _ _ _ _ pos dim hH wB
  have tbits := Nat.size_le_size trials
  have mul := Implementation.addressBits_mul_le (10^33) (x^34)
  have pow := Implementation.addressBits_pow_le x 34
  have xv : addressBits x ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  have fixed : addressBits (10^33) = 110 := by decide
  change addressBits T ≤ addressBits (10^33*x^34) at tbits
  have one := one_trial b r R x pos wB attemptsBound (by (dsimp [R,mrRounds]; omega))
  have all : T*(SearchLimits.trialMax b r R+3) ≤ 10^55*x^52 :=
    (Nat.mul_le_mul trials one).trans_eq (total_product x)
  have exp := Nat.pow_le_pow_right pos (by decide : 52 ≤ 128)
  have one128 := Nat.one_le_pow 128 x pos
  change 2*((18+(T*(SearchLimits.trialMax b r R+3)+3))+12) ≤ 10^60*x^128
  norm_num1; omega

end LinftySVP.Layered.Main.Impl.Prime
