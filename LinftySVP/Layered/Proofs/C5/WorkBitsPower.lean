import LinftySVP.Layered.Proofs.C5.CostExplicit1

/-! Positive monomial estimates for scalar word and operation counts.
A common base absorbs all literal coefficients, including the LLL constant. -/
namespace LinftySVP.Layered.Main.C5.WorkBits

def Large (x : ℕ) := 2^160 ≤ x

theorem Large.two {x} (h : Large x) : 2 ≤ x := le_trans (by decide : 2 ≤ 2^160) h

theorem Large.pow {x} (h : Large x) {k : ℕ} (hk : 1 ≤ k) : Large (x^k) :=
  h.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (by have := h.two; omega : 1 ≤ x) hk)

theorem power_raise {x n a b : ℕ} (h : Large x) (v : n ≤ x^a) (ab : a ≤ b) : n ≤ x^b :=
  v.trans (Nat.pow_le_pow_right (by have := h.two; omega) ab)

theorem power_add {x u v a b : ℕ} (hx : Large x) (hu : u ≤ x^a) (hv : v ≤ x^b) :
    u+v ≤ x^(max a b+1) := by
  have h₁ := power_raise hx hu (Nat.le_max_left a b)
  have h₂ := power_raise hx hv (Nat.le_max_right a b)
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans (by rw [←Nat.mul_two]; exact Nat.mul_le_mul_left _ hx.two)

theorem power_mul {x u v a b : ℕ} (hu : u ≤ x^a) (hv : v ≤ x^b) :
    u*v ≤ x^(a+b) := by rw [pow_add]; exact Nat.mul_le_mul hu hv

theorem power_pow {x u a : ℕ} (k : ℕ) (hu : u ≤ x^a) :
    u^k ≤ x^(a*k) := by rw [pow_mul]; exact Nat.pow_le_pow_left hu _

theorem power_one {x u : ℕ} (h : u ≤ x) : u ≤ x^1 := by simpa only [pow_one] using h

theorem power_literal {x n : ℕ} (hx : Large x) (h : n ≤ 2^160) : n ≤ x^1 :=
  power_one (h.trans hx)

/-- Infer a power for a positive arithmetic expression from bounds on its leaves. -/
syntax "cwork_monomial " term : tactic
macro_rules
  | `(tactic| cwork_monomial $h) => `(tactic| first
    | assumption
    | exact Nat.le_refl _
    | exact power_one (Nat.le_refl _)
    | apply power_one; assumption
    | apply power_add $h <;> cwork_monomial $h
    | apply power_mul <;> cwork_monomial $h
    | apply power_pow <;> cwork_monomial $h
    | exact power_literal $h (by decide))

/-- Check the inferred exponent against the stated one. -/
syntax "cwork_bound " term : tactic
macro_rules
  | `(tactic| cwork_bound $h) => `(tactic| (
    apply power_raise $h
    · with_reducible cwork_monomial $h
    · (first | decide | omega)))

end LinftySVP.Layered.Main.C5.WorkBits
