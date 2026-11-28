import LinftySVP.Layered.Impl.Gamma.Preparation

/-! The pivot construction uses the original fraction widths and the
reachable modulus width in its loop count. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Success
open Algorithm Model

def rowBits (a : Input) (p : ℕ) := a.n+a.S+p.size+2
def rowBound (a : Input) (p : ℕ) := Row.rawBound a.n (rowBits a p)

def fuel (a : Input) (p : ℕ) :=
  a.n*(17*a.n+58+30*(rowBound a p).size)+30*p.size+16*a.n*a.n+8*a.n+81

private theorem nextPower (x coeff degree : ℕ) :
    x*(coeff*x^degree) = coeff*x^(degree+1) := by rw [pow_succ]; ac_rfl

private theorem nextProduct (x a b degree : ℕ) :
    a*x^degree*(b*x) = b*a*x^(degree+1) := by rw [pow_succ]; ac_rfl

private theorem combine (x a i j : ℕ) :
    x^i*(a*x^j) = a*x^(i+j) := by rw [pow_add]; ac_rfl

theorem primeBits_le (a : Input) : primeBits a ≤ 10^26*a.X^94 := by
  let X := a.X
  have pos : 1 ≤ X := a.positive
  have hs : 1 ≤ a.S := by have e : a.S = _ := InputSize.size_eq a.B; omega
  have n : a.n ≤ X := by unfold X Input.X; omega
  have s : a.S ≤ X := by unfold X Input.X; omega
  have s1 : a.S+1 ≤ X := by unfold X Input.X; omega
  have power (i j : ℕ) (h : i ≤ j) : X^i ≤ X^j := Nat.pow_le_pow_right pos h
  have self (i : ℕ) (h : i ≠ 0) : X ≤ X^i := Nat.le_self_pow h X
  have nSq : a.n*a.n ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul n n
  have ns : a.n*a.S ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul n s
  have ns1 : a.n*(a.S+1) ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul n s1
  have two : 1 ≤ X^2 := Nat.one_le_pow _ _ pos
  have det : determinantEncodingBound a.B ≤ 16*X^2 := by
    change 2*(a.n*a.n+a.n*a.S)+4*(a.n*(a.S+1)+1)+3 ≤ _
    omega
  have n10 : a.n ≤ X^10 := n.trans (self 10 (by decide))
  have one10 : 1 ≤ X^10 := Nat.one_le_pow _ _ pos
  have one3 : 1 ≤ X^3 := Nat.one_le_pow _ _ pos
  have np3 := Nat.pow_le_pow_left n 3
  have sn4 := (Nat.pow_le_pow_left s 4).trans (power 4 10 (by decide))
  have term : X^7*(4*a.n^3+12) ≤ 16*X^10 := by
    calc
      _ ≤ X^7*(16*X^3) := Nat.mul_le_mul_left _ (by omega)
      _ = 16*X^10 := combine X 16 7 3
  have encoding : candidateEncodingBound a.B ≤ 2000*X^10 := by
    change 2*a.n+312*a.S^4+14+54*X^7*(4*a.n^3+12) ≤ _
    rw [Nat.mul_assoc]
    omega
  have v : a.n*candidateEncodingBound a.B ≤ 2000*X^11 :=
    (Nat.mul_le_mul n encoding).trans_eq (nextPower X 2000 10)
  have high : 36*hMajor a.n ≤ 10^25*X^94 := by
    unfold hMajor
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by (unfold X Input.X; omega)) 94)
  have det' := det.trans (Nat.mul_le_mul_left 16 (power 2 94 (by decide)))
  have cand' := v.trans (Nat.mul_le_mul_left 2000 (power 11 94 (by decide)))
  have dim' := n.trans (self 94 (by decide))
  have one : 1 ≤ X^94 := Nat.one_le_pow _ _ pos
  change primeBits a ≤ 10^26*X^94
  unfold primeBits
  omega

theorem fuel_le (a : Input) {p : ℕ} (pWidth : p.size ≤ primeBits a) :
    fuel a p ≤ overhead a.n a.S := by
  let X := a.X
  have pos : 1 ≤ X := a.positive
  have hn : a.n ≤ X := by unfold X Input.X; omega
  have pW : p.size ≤ 10^26*X^94 := pWidth.trans (primeBits_le a)
  have x94 : X ≤ X^94 := Nat.le_self_pow (by decide) _
  have row : rowBits a p ≤ 10^27*X^94 := by
    have s : a.n+a.S+2 ≤ 2*X := by unfold X Input.X; omega
    unfold rowBits
    omega
  have xp : a.n+3 ≤ 4*X := by omega
  have raw : (rowBound a p).size ≤ 10^28*X^95 := by
    rw [rowBound,Row.rawBound_size]
    have prod := (Nat.mul_le_mul row xp).trans_eq (nextProduct X (10^27) 4 94)
    have product : rowBits a p*(a.n+3) ≤ 4*10^27*X^95 := prod
    have one : 1 ≤ X^95 := Nat.one_le_pow _ _ pos
    omega
  have one95 : 1 ≤ X^95 := Nat.one_le_pow _ _ pos
  have n95 : a.n ≤ X^95 := hn.trans (Nat.le_self_pow (by decide) _)
  have main : a.n*(17*a.n+58+30*(rowBound a p).size) ≤ 10^31*X^96 :=
    (Nat.mul_le_mul hn (by omega)).trans_eq (nextPower X (10^31) 95)
  have small : a.n*a.n ≤ X^96 := (by rw [pow_two]; exact Nat.mul_le_mul hn hn : a.n*a.n ≤ X^2).trans
    (Nat.pow_le_pow_right pos (by decide))
  have c96 := pW.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide : 94 ≤ 96)))
  have n96 := hn.trans (Nat.le_self_pow (by decide : 96 ≠ 0) X)
  have one96 : 1 ≤ X^96 := Nat.one_le_pow _ _ pos
  have fee : fuel a p ≤ 10^35*X^96 := by
    unfold fuel
    rw [Nat.mul_assoc 16 a.n a.n]
    omega
  change fuel a p ≤ 10^60*X^128
  exact fee.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 1 ≤ 10) (by decide))
    (Nat.pow_le_pow_right pos (by decide)))

end LinftySVP.Layered.Main.Impl.Gamma.Success
