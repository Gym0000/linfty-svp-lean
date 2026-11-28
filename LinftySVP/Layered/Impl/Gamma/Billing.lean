import LinftySVP.Layered.Impl.Gamma.Preparation

/-! Bounds for the actual placed Gamma paths in the frozen window tariff. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Billing
open Algorithm Structured Model Implementation

private theorem square_plus (a : Input) :
    (Preparation.width a+1)^2 ≤ 25*(Preparation.scale a)^4 := by
  let t := Preparation.scale a
  have sq : 1 ≤ t^2 := Nat.one_le_pow _ _ (by have := Preparation.scale_ge a; omega)
  have calcWidth : 4*t^2+1 ≤ 5*t^2 := by omega
  change (4*t^2+1)^2 ≤ 25*t^4
  exact (Nat.pow_le_pow_left calcWidth _).trans_eq (by ring)

theorem body_fee (a : Input) {w : Window} (fit : stdWidth a ≤ w.width)
    {k : ℕ} (fuel : k ≤ 1000*(Preparation.scale a)^2) (L : ℕ) :
    Charge.unit w (Preparation.width a) L*k ≤ w.unit L := by
  let t := Preparation.scale a
  let W := (w.env L).width
  let A := addressBits (max w.hi L)
  have large : 10 ≤ t := Preparation.scale_ge a
  have hEnv : W = w.width+A+2 := rfl
  have w0 : 100*t^6 ≤ w.width := fit
  have as : A ≤ W := by omega
  have wOne : 1 ≤ W := by omega
  have tPow : 10000 ≤ t^4 := (Nat.pow_le_pow_left large 4)
  have wBig : 500 ≤ W := by
    have big : 10^6 ≤ t^6 := Nat.pow_le_pow_left large 6
    omega
  have p : (Preparation.width a+1)^2 ≤ 25*t^4 := square_plus a
  have tariff : Charge.unit w (Preparation.width a) L ≤ 6*W+25*t^4 := by
    change 1+3*A+2*W+(Preparation.width a+1)^2 ≤ _
    omega
  have pBound : 12000*t^2 ≤ 100*t^6 := by
    calc
      _ = 12000*t^2 := rfl
      _ ≤ (100*t^4)*t^2 := Nat.mul_le_mul_right (t^2) (show 12000 ≤ 100*t^4 from by omega)
      _ = 100*t^6 := by ring
  have lin : 12*k ≤ W := by
    have m := Nat.mul_le_mul_left 12 fuel
    change k ≤ 1000*t^2 at fuel
    change 12*k ≤ 12*(1000*t^2) at m
    omega
  have first : 2*(6*W*k) ≤ W^2 := by
    calc
      _ = (12*k)*W := by ring
      _ ≤ W*W := Nat.mul_le_mul_right _ lin
      _ = W^2 := by ring
  have second : 2*(25*t^4*k) ≤ W^2 := by
    calc
      _ ≤ 2*(25*t^4*(1000*t^2)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ fuel)
      _ = 50000*t^6 := by ring
      _ ≤ 500*W := by have := Nat.mul_le_mul_left 500 (by omega); omega
      _ ≤ W*W := Nat.mul_le_mul_right _ wBig
      _ = W^2 := by ring
  have sum : (6*W+25*t^4)*k ≤ W^2 := by rw [Nat.add_mul]; omega
  refine ((Nat.mul_le_mul_right k tariff).trans sum).trans ?_
  change W^2 ≤ 1+3*A+(W+1)^2
  have q : W^2 ≤ (W+1)^2 := Nat.pow_le_pow_left (Nat.le_succ W) 2
  omega

theorem draw_width (a : Input) {p : ℕ} (hm : 0 < p^a.n-1)
    (pWidth : p.size ≤ payloadBits a) :
    (Sampler.params a p hm).W ≤ Preparation.width a := by
  let c := Sampler.params a p hm
  let t := Preparation.scale a
  let R := t^2
  let D := 2^R
  have large : 10 ≤ t := Preparation.scale_ge a
  have tR : t ≤ R := Nat.le_self_pow (by decide) _
  have pw := Preparation.power_width a pWidth
  have cw : addressBits c.m ≤ R := (Nat.size_le_size (Nat.sub_le ..)).trans pw
  have mk : c.k ≤ R := (Nat.clog_le_of_le_pow (Nat.lt_size_self c.m).le).trans cw
  have mD : c.m ≤ D := (Nat.size_le.mp cw).le
  have kD : c.k ≤ D := mk.trans Nat.lt_two_pow_self.le
  have rT : c.r ≤ t := by
    have boot : ClosureThreshold.width a.n a.S ≤ payloadBits a := by unfold payloadBits bootstrapBits; omega
    exact (ClosureThreshold.attempts_value a.n a.S).trans (boot.trans (by unfold t Preparation.scale; omega))
  have rD : c.r ≤ D := (rT.trans tR).trans Nat.lt_two_pow_self.le
  have bin : 2^c.k ≤ D := Nat.pow_le_pow_right (by decide) mk
  have minD : 265 ≤ D := (by decide : 265 ≤ 2^9).trans
    (Nat.pow_le_pow_right (by decide) (show 9 ≤ R by omega))
  have cap : c.cap ≤ 8*D := by
    unfold Pilot.CoordinateDraw.Params.cap
    rw [Sampler.top_eq hm]
    omega
  have dig := Nat.size_le_size cap
  have eq : 8*D = 2^(R+3) := by rw [pow_add]; exact Nat.mul_comm 8 (2^R)
  rw [eq,Nat.size_pow] at dig
  have r4 : R+4 ≤ 4*R := by omega
  exact dig.trans r4

theorem sampler_fee (a : Input) {w : Window} (fit : stdWidth a ≤ w.width)
    {p : ℕ} (hm : 0 < p^a.n-1) (pWidth : p.size ≤ payloadBits a) (cells : 257 ≤ w.hi)
    (L : ℕ) :
    4*(Sampler.params a p hm).unit L ≤ w.unit L := by
  let t := Preparation.scale a
  let c := Sampler.params a p hm
  let W := (w.env L).width
  let A := addressBits (max w.hi L)
  have large : 10 ≤ t := Preparation.scale_ge a
  have hEnv : W = w.width+A+2 := rfl
  have w0 : 100*t^6 ≤ w.width := fit
  have aw : A+1 ≤ W := by omega
  have cA : c.A L ≤ A := Nat.size_le_size (max_le_max ((Sampler.top_eq hm).trans_le cells) le_rfl)
  have pw := Nat.pow_le_pow_left (Nat.add_le_add_right (draw_width a hm pWidth) 1) 2
  have widthPart : (c.W+1)^2 ≤ 25*t^4 := pw.trans (square_plus a)
  have w4 : 100*t^4 ≤ W := (Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_right (show 1 ≤ t by omega) (by decide : 4 ≤ 6))).trans (by omega)
  have wBig : 17 ≤ W := by
    have big : 10^6 ≤ t^6 := Nat.pow_le_pow_left large 6
    omega
  have low : 4*c.unit L ≤ 17*W := by
    change 4*(1+3*c.A L+(c.W+1)^2) ≤ _
    omega
  refine low.trans ((Nat.mul_le_mul_right W wBig).trans ?_)
  change W*W ≤ 1+3*A+(W+1)^2
  have q : W^2 ≤ (W+1)^2 := Nat.pow_le_pow_left (Nat.le_succ W) 2
  rw [pow_two W] at q
  omega

end LinftySVP.Layered.Main.Impl.Gamma.Billing
