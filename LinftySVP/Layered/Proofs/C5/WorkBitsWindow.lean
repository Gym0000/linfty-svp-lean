import LinftySVP.Layered.Proofs.C5.WorkBitsPower

namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26

/-- Convert the concrete reduction charge to the public operand width at
any Gamma site, including a composite passing the primality filter. -/
theorem gamma_word {a : Input} {ell : ℚ} (he : ell ∈ scaleGrid a.B a.valid.1)
    {g : Gamma a.n} (hg : GammaAt a ell g) {v : ℕ}
    (cost : v ≤ 3^a.n*(max (2^160) (width g.basis))^(10^80)) : v.size ≤ stdWidth a := by
  let N := a.n+a.S+payloadBits a+2
  have np : a.n ≤ N := by dsimp [N]; omega
  have pp : payloadBits a ≤ N := by dsimp [N]; omega
  have floor : 10^20 * 2^256 ≤ N := by
    have q : 10^20*(a.n+a.S+2)^256 ≤ payloadBits a := Nat.le_add_left .. 
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 ≤ a.n+a.S+2) 256)).trans (q.trans pp)
  have big : 2^160 ≤ N := (by decide : 2^160 ≤ 10^20*2^256).trans floor
  have exponent : 10^80 ≤ N := (by decide : 10^80 ≤ 10^20*2^256).trans floor
  have nn : 1 ≤ N := by omega
  have lepow {i j : ℕ} (ij : i ≤ j) := Nat.pow_le_pow_right nn ij
  have n3 : N ≤ N^3 := by simpa only [pow_one] using lepow (by decide : 1 ≤ 3)
  have n2 : N^2 ≤ N^3 := lepow (by decide)
  have width_bound : width g.basis ≤ N^4 := by
    have u := gamma_width a ell he g hg
    have cmp : 2*a.n+2*(2*a.n+1)+a.n*a.n*(4*payloadBits a+3)+1 ≤
        2*N+2*(2*N+1)+N*N*(4*N+3)+1 := by gcongr
    have one := Nat.one_le_pow 3 N nn
    have poly : 2*N+2*(2*N+1)+N*N*(4*N+3)+1 ≤ 16*N^3 := by nlinarith
    exact (u.trans (cmp.trans poly)).trans (by rw [pow_succ N 3, Nat.mul_comm 16]; gcongr; omega)
  have w : max (2^160) (width g.basis) ≤ N^4 := max_le (big.trans (by
    simpa only [pow_one] using lepow (by decide : 1 ≤ 4))) width_bound
  let X := max (2^160) (width g.basis)
  have p₁ : 3^a.n ≤ 2^(2*a.n) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have p₂ : X^(10^80) ≤ 2^(X*(10^80)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have q : X*(10^80) ≤ N^5 := by rw [pow_succ N 4]; exact Nat.mul_le_mul w exponent
  have n6 : N ≤ N^6 := by simpa only [pow_one] using lepow (by decide : 1 ≤ 6)
  have p6 : N^5 ≤ N^6 := lepow (by decide)
  have pos := Nat.one_le_pow 6 N nn
  have fit : 2*a.n+X*(10^80) < 100*N^6 := by omega
  apply Nat.size_le.mpr
  apply cost.trans_lt
  apply (Nat.mul_le_mul p₁ p₂).trans_lt
  rw [←pow_add]
  exact Nat.pow_lt_pow_right (by decide) fit

end LinftySVP.Layered.Main.C5.WorkBits
