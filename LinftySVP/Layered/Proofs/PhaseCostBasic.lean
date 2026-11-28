import LinftySVP.Layered.Main.Obligations

/-! Support-wise operation bounds and original-input growth for the phase proofs. -/

noncomputable section

namespace LinftySVP.Layered.Main.PhaseCosts
open Algorithm Structured Model Preprocessing.ClosureB07Polynomial

theorem ops_mono {α : Type*} {c : Comp α} {K L : ℕ} (h : c.OpsLe K) (hle : K ≤ L) :
    c.OpsLe L :=
  fun v hv => (h v hv).trans hle

theorem pure_ops {α : Type*} (v : α) : (Comp.pure v).OpsLe 0 :=
  fun x hx => by obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx; exact le_rfl

theorem costed_ops {α : Type*} (fee : ℕ) (v : α) : (costed fee v).OpsLe fee :=
  Comp.opsLe_pay_pure fee v

theorem map_ops {α β : Type*} (f : α → β) {c : Comp α} {K : ℕ} (h : c.OpsLe K) :
    (mapC f c).OpsLe K := by
  simpa only [mapC, Nat.add_zero] using
    (Comp.opsLe_bind h (fun x _ => pure_ops (f x)))

theorem andThen_ops {α β : Type} {c : Comp (Answer α)} {f : α → Comp (Answer β)}
    {I J : ℕ} (hc : c.OpsLe I)
    (hf : ∀ x, Except.ok x ∈ c.value.support → (f x).OpsLe J) :
    (andThen c f).OpsLe (I+J) := by
  apply Comp.opsLe_bind hc
  intro v hv
  cases v with
  | error e => exact ops_mono (pure_ops (.error e : Answer β)) (Nat.zero_le _)
  | ok x => exact hf x hv

def drawCost (s b : ℕ) : ℕ := 29*s*(b+1)+18

theorem uniform_ops {m s b : ℕ} (hm : m ≤ 2^b) : (uniform m s).OpsLe (drawCost s b) := by
  apply ops_mono (map_ops _ (Pilot.CoordinateDraw.model_ops m s))
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (29*s)
    (Nat.add_le_add_right (Nat.clog_le_of_le_pow hm) 1)) 18

theorem pow_le_two_pow_mul {m b : ℕ} (hm : m ≤ 2^b) (n : ℕ) : m^n ≤ 2^(b*n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hm _

theorem dim_poly : Poly Input.X Input.n :=
  Poly.argument.mono (fun a => show a.n ≤ a.n+a.S+1 by omega)

theorem payload_poly : Poly Input.X payloadBits :=
  rootWidth_poly.mono payload_fits_word

theorem fee_poly : Poly Input.X (fun a => overhead a.n a.S) :=
  (Poly.constant (10^60)).mul (Poly.argument.pow 128)

theorem attempts_poly : Poly Input.X (fun a => attempts a.n a.S) := by
  have w : Poly Input.X (fun a => Implementation.ClosureThreshold.width a.n a.S) :=
    (Poly.constant 10000000).mul (Poly.argument.pow 6)
  apply ((w.add Input.positive dim_poly).add Input.positive (Poly.constant 20)).mono
  intro a
  change Implementation.ClosureThreshold.attempts a.n a.S ≤ _
  rw [Implementation.ClosureThreshold.attempts_eq]
  have h := Implementation.ClosureThreshold.calls_width a.n a.S
  have hb : Nat.clog 2 (Implementation.ClosureThreshold.calls a.n a.S) ≤
      addressBits (Implementation.ClosureThreshold.calls a.n a.S) :=
    Nat.clog_le_of_le_pow (Nat.lt_size_self _).le
  omega

theorem draw_poly {f : Input → ℕ} (h : Poly Input.X f) :
    Poly Input.X (fun a => drawCost (attempts a.n a.S) (f a)) :=
  (((Poly.constant 29).mul attempts_poly).mul
    (h.add Input.positive (Poly.constant 1))).add Input.positive (Poly.constant 18)

theorem bernoulli_ops {q : ℚ} {s b : ℕ} (h : q.den ≤ 2^b) :
    (bernoulli q s).OpsLe (drawCost s b+2) :=
  andThen_ops (uniform_ops h) (fun _ _ => costed_ops _ _)

theorem h_major_poly : Poly Input.X (fun a => hMajor a.n) :=
  (Poly.constant (8*32^14)).mul ((dim_poly.add Input.positive (Poly.constant 2)).pow 94)

private theorem two_pow_h_le (n : ℕ) : (2 : ℕ)^h n ≤ hMajor n := by
  exact_mod_cast two_pow_h_poly_bound n

theorem list_cap_exp : Exp Input.n Input.X (fun a => Lcap a.n) := by
  apply (Exp.exponential.mulPoly (h_major_poly.pow 5)).mono
  intro a
  calc
    Lcap a.n = k a.n*(2^h a.n)^5 := by
      change 2^(3*h a.n)*k a.n*2^(2*h a.n) = _
      rw [mul_comm 3, mul_comm 2 (h a.n), pow_mul, pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul (k_le_three_pow a.n) (Nat.pow_le_pow_left (two_pow_h_le a.n) 5)

theorem work_cap_exp : Exp Input.n Input.X (fun a => Wcap a.n a.S) := by
  apply ((Exp.exponential.mulPoly (h_major_poly.pow 8)).mulPoly fee_poly).mono
  intro a
  change Implementation.ClosureThreshold.Wmax a.n a.S ≤ _
  rw [Implementation.ClosureThreshold.Wmax_eq, mul_comm 8, pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_h_le a.n) 8))

end LinftySVP.Layered.Main.PhaseCosts
