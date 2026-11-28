import LinftySVP.Layered.Impl.Terminal.Cofactors
import LinftySVP.Layered.Impl.Terminal.MatrixDet

/-! Widths of the unreduced rational row accumulator and the determinants
that actually feed it. Common denominators accumulate one coordinate at a time. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Structured Model Kit Directory.MatrixFill
open Prime.Prepare.Bird (unit growth)
open private Bird.last_signed from LinftySVP.Layered.Impl.Terminal.Bird

def ratFits (q : ℚ) (B : ℕ) := bits q.num ≤ B ∧ bits (q.den : ℤ) ≤ B
def Fraction.fits (r : Fraction) (A : ℕ) := bits r.num ≤ A ∧ bits (r.den : ℤ) ≤ A
def delta (x z : ℚ) := x.num*(z.den : ℤ)-z.num*(x.den : ℤ)
def common (x z : ℚ) : ℤ := (x.den : ℤ)*z.den

structure Products (r : Fraction) (c : ℤ) (x z : ℚ) (A B C : ℕ) : Prop where
  first : bits (x.num*(z.den : ℤ)) ≤ 2*B
  second : bits (z.num*(x.den : ℤ)) ≤ 2*B
  diff : bits (delta x z) ≤ 2*B+1
  denominator : bits (common x z) ≤ 2*B
  weighted : bits (delta x z*c) ≤ 2*B+1+C
  contribution : bits (delta x z*c*(r.den : ℤ)) ≤ A+2*B+C+1
  prior : bits (r.num*common x z) ≤ A+2*B
  next : (addCoordinate r c x z).fits (A+2*B+C+2)

theorem products {r : Fraction} {c : ℤ} {x z : ℚ} {A B C : ℕ} (rB : r.fits A) (cb : bits c ≤ C) (xB : ratFits x B)
    (zB : ratFits z B) : Products r c x z A B C := by
  obtain ⟨rn,rd⟩ := rB; obtain ⟨xn,xd⟩ := xB; obtain ⟨zn,zd⟩ := zB
  have one := (Random.bits_mul_le x.num (z.den : ℤ)).trans (show bits x.num+bits (z.den : ℤ) ≤ 2*B by omega)
  have two := (Random.bits_mul_le z.num (x.den : ℤ)).trans (show bits z.num+bits (x.den : ℤ) ≤ 2*B by omega)
  have dif : bits (delta x z) ≤ 2*B+1 := Random.bits_sub_le _ _ one two
  have den : bits (common x z) ≤ 2*B := (Random.bits_mul_le _ _).trans (by omega)
  have coeff := (Random.bits_mul_le (delta x z) c).trans (show bits (delta x z)+bits c ≤ 2*B+1+C by omega)
  have rhs := (Random.bits_mul_le (delta x z*c) (r.den : ℤ)).trans (show _ ≤ A+2*B+C+1 by omega)
  have lhs := (Random.bits_mul_le r.num (common x z)).trans (show _ ≤ A+2*B by omega)
  have out := Random.bits_add_le _ _ (lhs.trans (by omega : A+2*B ≤ A+2*B+C+1)) rhs
  have weight := (Random.bits_mul_le (r.den : ℤ) (common x z)).trans (show _ ≤ A+2*B by omega)
  refine ⟨one,two,dif,den,coeff,rhs,lhs,?_,?_⟩
  · simpa only [addCoordinate,delta,common,Nat.cast_mul,Nat.add_assoc] using out
  · simpa only [addCoordinate,common,Nat.cast_mul] using weight.trans (by omega : A+2*B ≤ A+2*B+C+2)

def magnitude (a : Input) := a.n+a.S+payloadBits a+2
def coefficientBits (a : Input) := 8*(magnitude a)^2
def rowBits (a : Input) (i : ℕ) := 1+i*(2*payloadBits a+coefficientBits a+2)

private theorem growth_bits (a : Input) : addressBits (growth a) ≤ 7*magnitude a := by
  have u : addressBits (unit a)=2*a.S+4 := by change (2^(2*a.S+3)).size=_; rw [Nat.size_pow]
  have f := Implementation.addressBits_mul_le 2 (a.n+1)
  have g := Implementation.addressBits_mul_le (2*(a.n+1)) (unit a)
  have len := Nat.size_le.mpr (Nat.lt_two_pow_self (n := a.n+1))
  change addressBits (a.n+1) ≤ a.n+1 at len
  change addressBits (growth a) ≤ addressBits (2*(a.n+1))+addressBits (unit a) at g
  rw [u] at g; rw [show addressBits 2=2 by decide] at f
  unfold magnitude; omega

private theorem det_budget (a : Input) : (Prime.Prepare.Bird.bound a (a.n-1)).size ≤ coefficientBits a := by
  have n : a.n-1+1 ≤ magnitude a := by unfold magnitude; omega
  have square := Nat.one_le_pow 2 (magnitude a) (by (unfold magnitude; omega))
  have pow := Implementation.addressBits_pow_le (growth a) (a.n-1+1)
  have prod := Nat.mul_le_mul n (growth_bits a)
  rw [show magnitude a*(7*magnitude a)=7*(magnitude a)^2 by ring] at prod
  change addressBits ((growth a)^(a.n-1+1)) ≤ 8*(magnitude a)^2
  omega

theorem signed_bits (a : Input) (j : Fin a.n) (k : Option (Fin a.n)) : bits (signed a j k) ≤ coefficientBits a := by
  let A := flat (matrix a j k)
  have eqn := Bird.last_signed a.valid.1 A (flat_size _)
  change Bird.stage a.n (flat (matrix a j k)) (a.n-1) 0 0=parity a.n*(Matrix.ofArray _ _).det at eqn
  rw [flat_matrix] at eqn
  have grow := Bird.stage_bound a A (matrix_bound a j k) (a.n-1) 0 a.valid.1 0 a.valid.1
  rw [show Bird.stage a.n A (a.n-1) 0 0=signed a j k from eqn] at grow
  exact (Nat.size_le_size grow).trans (det_budget a)

theorem row_room (a : Input) {i : ℕ} (hi : i ≤ a.n) :
    rowBits a i+4*coefficientBits a+4*payloadBits a+10 ≤ stdWidth a := by
  let X := magnitude a
  have n : i ≤ X := hi.trans (by dsimp [X,magnitude]; omega)
  have b : payloadBits a ≤ X := by dsimp [X,magnitude]; omega
  have z : 2 ≤ X := by dsimp [X,magnitude]; omega
  have p2 : X ≤ X^2 := Nat.le_self_pow (by decide) _
  have p3 : X^2 ≤ X^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have p6 : X^3 ≤ X^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have prod := Nat.mul_le_mul n (show 2*payloadBits a+coefficientBits a+2 ≤ 12*X^2 by change _+8*X^2+2 ≤ _; omega)
  rw [show X*(12*X^2)=12*X^3 by ring] at prod
  change 1+i*(2*payloadBits a+coefficientBits a+2)+4*(8*X^2)+4*payloadBits a+10 ≤ 100*X^6
  omega

end LinftySVP.Layered.Main.Impl.Terminal.Label
