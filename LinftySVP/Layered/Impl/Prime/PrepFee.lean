import LinftySVP.Layered.Impl.Prime.Charge

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Model

def preparationBudget (n S Y : ℕ) :=
  70*(S+n*n+1) + 100*(n+1)^4 + (7*computedDepth n+5*h n+160) +
  (18*n.size+9*(4*h n).size+45) + (200*(n+h n+1)) +
  (9*(8*h n).size+5*Nat.clog 2 (Implementation.ClosureThreshold.calls n S)+5*(2*Y).size+5*(primeTrials n Y).size+282)

open private search_bits trial_cap from LinftySVP.Layered.Impl.Prime.Charge

theorem preparation_fee (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1) :
    2*preparationBudget a.n a.S (primeSearchLower a.B ell) ≤ overhead a.n a.S := by
  let x := a.X
  let Y := primeSearchLower a.B ell
  let H := h a.n
  let T := primeTrials a.n Y
  let b := (2*Y).size
  let d := computedDepth a.n
  let c := Implementation.ClosureThreshold.calls a.n a.S
  have pos : 1 ≤ x := a.positive
  have dim : a.n+1 ≤ x := by dsimp [x,Input.X]; omega
  have sz : a.S ≤ x := by dsimp [x,Input.X]; omega
  have n2 : a.n*a.n ≤ x^2 := (Nat.mul_le_mul (by omega : a.n ≤ x) (by omega : a.n ≤ x)).trans_eq (sq x).symm
  have n4 := Nat.pow_le_pow_left dim 4
  have Hbound : H ≤ 10^7*x^6 := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
  have dBound : d ≤ 304*x^6 := (computedDepth_le_searchBound a.n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 6))
  have hlog : Nat.clog 2 c ≤ 10^7*x^6 := by
    have le := Implementation.ClosureThreshold.attempts_value a.n a.S
    rw [Implementation.ClosureThreshold.attempts_eq] at le
    change Nat.clog 2 c+a.n+20 ≤ 10^7*x^6 at le; omega
  have width : b+1 ≤ 10^9*x^11 := search_bits a ell he
  have count : T ≤ 10^33*x^34 := trial_cap _ _ _ _ pos (by omega) Hbound width
  have self (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have sH := self (4*H); have sT := self T; have sE := self (8*H); have sn := self a.n
  have dom (j : ℕ) (le : j ≤ 128) := Nat.pow_le_pow_right pos le
  have x1 : x ≤ x^128 := Nat.le_self_pow (by decide) x
  have xx := dom 2 (by decide); have x4 := dom 4 (by decide); have x6 := dom 6 (by decide)
  have x11 := dom 11 (by decide); have x34 := dom 34 (by decide); have one := Nat.one_le_pow 128 x pos
  change 2*(70*(a.S+a.n*a.n+1)+100*(a.n+1)^4+(7*d+5*H+160)+(18*a.n.size+9*(4*H).size+45)+
    (200*(a.n+H+1))+(9*(8*H).size+5*Nat.clog 2 c+5*b+5*T.size+282)) ≤ 10^60*x^128
  norm_num1; omega

end LinftySVP.Layered.Main.Impl.Prime.Prepare
