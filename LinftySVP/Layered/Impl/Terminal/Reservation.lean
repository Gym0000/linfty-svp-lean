import LinftySVP.Layered.Impl.Terminal.FirstQuery

/-! The first reservation is always payable at the frozen Wcap for the two
capped lists. Later group and report guards may still be refused. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
open Algorithm Structured Model Kit

theorem first_reservation (n S l r : ℕ) (left : l ≤ Lcap n) (right : r ≤ Lcap n) :
    (1+l+r)*overhead n S ≤ Wcap n S := by
  let H := 2^h n
  have h₁ : n+2 ≤ (n+2)^10 := Nat.le_self_pow (by decide) _
  have h₂ := Nat.le_mul_of_pos_left ((n+2)^10) (Q_pos n)
  have big : 2 ≤ H := by have := parameter_le_two_pow_h n; dsimp [H]; omega
  have list : Lcap n = k n * H^5 := by
    change Implementation.ClosureThreshold.Lmax n = _
    rw [Implementation.ClosureThreshold.Lmax_eq]
    dsimp [H]
    rw [Nat.mul_comm 3 (h n),Nat.mul_comm 2 (h n),pow_mul,pow_mul]
    ring
  have bound : Lcap n ≤ 3^n*H^5 := list ▸ Nat.mul_le_mul_right _ (k_le_three_pow n)
  have extra : 3 ≤ H^3 := (by decide : 3 ≤ 2^3).trans (Nat.pow_le_pow_left big _)
  have pos : 0 < 3^n*H^5 := by dsimp [H]; positivity
  have grow := Nat.mul_le_mul_left (3^n*H^5) extra
  have amount : 1+l+r ≤ 3^n*H^8 := by
    rw [show 8=5+3 by decide,pow_add,← Nat.mul_assoc]
    omega
  change _ ≤ 3^n*2^(8*h n)*overhead n S
  rw [Nat.mul_comm 8 (h n),pow_mul]
  exact Nat.mul_le_mul_right _ amount

theorem first_guard {a : Input} {red : Reduction} {d : GridData a.n} {z xs ys b}
    (dom : (Request.terminal (a := a) d z xs ys b).domain red) :
    let fee := (1+xs.length+ys.length)*overhead a.n a.S
    Model.guardWork (Wcap a.n a.S) fee = .ok (Wcap a.n a.S-fee) := by
  let p := Request.terminal (a := a) d z xs ys b
  have caps := p.listsFit_of_domain red dom
  dsimp only
  rw [Model.guardWork_def,ite_eq_left (first_reservation a.n a.S xs.length ys.length caps.1 caps.2)]

end LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
