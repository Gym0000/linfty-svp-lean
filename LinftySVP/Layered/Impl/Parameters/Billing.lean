import LinftySVP.Layered.Impl.Parameters.Machine
import LinftySVP.Layered.Impl.Parameters.EndpointValues
import LinftySVP.Layered.Impl.Parameters.GridLoop

/-! Explicit bounds in the frozen input size. Bird's signed determinant is
run once for the original matrix and once for each Cramer numerator. The
quadratic word cost is already present in Window.unit for every executed step. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Billing
open Algorithm Model
open Prime.Prepare.Bird (passMax detSteps detSteps_le)

private theorem X_bounds (a : Input) :
    a.n+1 ≤ a.X ∧ a.S ≤ a.X ∧ 1 ≤ a.X := by unfold Input.X; omega

private theorem inverse (a : Input) : InverseMatrix.fuel a.n a.S ≤ 1200*a.X^6 := by
  let X := a.X
  obtain ⟨n1,s,pos⟩ := X_bounds a
  change a.n+1 ≤ X at n1; change a.S ≤ X at s; change 1 ≤ X at pos
  have n : a.n ≤ X := by omega
  have below (e f : ℕ) (h : e ≤ f) : X^e ≤ X^f := Nat.pow_le_pow_right pos h
  have one (e : ℕ) : 1 ≤ X^e := Nat.one_le_pow _ _ pos
  have nSq : a.n*a.n ≤ X^2 := by rw [sq]; exact Nat.mul_le_mul n n
  have ns : a.n*a.S ≤ X^2 := by rw [sq]; exact Nat.mul_le_mul n s
  have inner : 1+a.n*a.S ≤ 2*X^2 := by have := one 2; omega
  have mult := Nat.mul_le_mul n inner
  rw [show X*(2*X^2) = 2*X^3 by ring] at mult
  have e : InverseBounds.entryBits a.n a.S ≤ 4*X^3 := by
    unfold InverseBounds.entryBits
    have sx := s.trans (Nat.le_self_pow (by decide : 3 ≠ 0) X)
    have := one 3; omega
  have ne := Nat.mul_le_mul n e
  rw [show X*(4*X^3) = 4*X^4 by ring] at ne
  have B : InverseBounds.detBits a.n a.S ≤ 6*X^4 := by
    unfold InverseBounds.detBits; have := below 2 4 (by decide); have := one 4; omega
  have bird : (a.n-1)*(passMax a.n+3) ≤ 100*X^4 := by
    have bd := (detSteps_le a.n).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left n1 4))
    unfold detSteps at bd; omega
  have c : Leaf.InverseTable.cellBound a.n (InverseBounds.detBits a.n a.S)+3 ≤ 620*X^4 := by
    unfold Leaf.InverseTable.cellBound
    have n4 := n.trans (Nat.le_self_pow (by decide : 4 ≠ 0) X)
    have := below 2 4 (by decide); have := one 4; omega
  have cells := Nat.mul_le_mul nSq c
  rw [show X^2*(620*X^4) = 620*X^6 by ring] at cells
  unfold InverseMatrix.fuel
  have := below 2 6 (by decide); have := below 4 6 (by decide); have := one 6
  change _ ≤ 1200*X^6
  omega

private theorem dimensions (a : Input) : Dimensions.fuel a.n ≤ 3000000000*a.X^6 := by
  obtain ⟨n1,s,pos⟩ := X_bounds a
  have depth := (computedDepth_le_searchBound a.n).trans
    (Nat.mul_le_mul_left 304 (Nat.pow_le_pow_left n1 6))
  have h := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
  change Algorithm.h a.n ≤ 10000000*a.X^6 at h
  have xn := Nat.le_self_pow (by decide : 6 ≠ 0) a.X
  have one := Nat.one_le_pow 6 a.X pos
  unfold Dimensions.fuel; omega

private theorem scans (a : Input) : 100+a.n*(36*a.n+27)+30*Endpoints.lineWidth a ≤ 2000*a.X^5 := by
  obtain ⟨n1,s,pos⟩ := X_bounds a
  have n : a.n ≤ a.X := by omega
  have s4 := Nat.pow_le_pow_left s 4
  have x4 := Nat.le_self_pow (by decide : 4 ≠ 0) a.X
  have one := Nat.one_le_pow 4 a.X pos
  have en : Endpoints.entryWidth a+1 ≤ 55*a.X^4 := by unfold Endpoints.entryWidth; omega
  have row := Nat.mul_le_mul n en
  rw [show a.X*(55*a.X^4) = 55*a.X^5 by ring] at row
  have sq := Nat.mul_le_mul n (by omega : 36*a.n+27 ≤ 63*a.X)
  rw [show a.X*(63*a.X) = 63*a.X^2 by ring] at sq
  have := Nat.pow_le_pow_right pos (by decide : 2 ≤ 5)
  have := Nat.one_le_pow 5 a.X pos
  unfold Endpoints.lineWidth; omega

private theorem scales (a : Input) : Grid.fuel a ≤ 4000000*a.X^17 := by
  obtain ⟨_,_,pos⟩ := X_bounds a
  have count : Grid.count a ≤ 55*a.X^7 := by
    have h := Grid.count_le a
    change Grid.count a ≤ 54*a.X^7+1 at h
    have := Nat.one_le_pow 7 a.X pos; omega
  have terms := Grid.width_price a
  have base : Grid.stepFuel a+3 ≤ 72653*a.X^10 := by
    unfold Grid.stepFuel; have := Nat.one_le_pow 10 a.X pos; omega
  have p := Nat.mul_le_mul count base
  rw [show 55*a.X^7*(72653*a.X^10) = 3995915*a.X^17 by ring] at p
  have := Nat.one_le_pow 17 a.X pos
  unfold Grid.fuel; omega

def total (a : Input) := InverseMatrix.fuel a.n a.S + (17+2*(100+a.n*(36*a.n+27)+30*Endpoints.lineWidth a))+
  Dimensions.fuel a.n + (9+(8*(wordsB a.B).length+3)+16) + Grid.fuel a + 5

theorem within_price (a : Input) : total a ≤ overhead a.n a.S := by
  have inv := inverse a
  have dim := dimensions a
  have norm := scans a
  have grid := scales a
  obtain ⟨n1,s,pos⟩ := X_bounds a
  have n : a.n ≤ a.X := by omega
  have sq : a.n*a.n ≤ a.X^2 := by rw [sq]; exact Nat.mul_le_mul n n
  have len := ExactSmall.Clear.size_words a.B
  have mon (i : ℕ) (h : i ≤ 128) := Nat.pow_le_pow_right pos h
  have := mon 2 (by decide); have := mon 5 (by decide)
  have := mon 6 (by decide); have := mon 17 (by decide)
  have one := Nat.one_le_pow 128 a.X pos
  change total a ≤ 10^60*a.X^128
  unfold total; omega

end LinftySVP.Layered.Main.Impl.Parameters.Billing
