import LinftySVP.Layered.Enumeration.Impl.Dispatch.Code
import LinftySVP.Layered.Enumeration.Impl.Amplify.PayloadLength

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm LinftySVP.Layered.Main

/-- The seed scan, power loops, and both branch-dependent packet moves. -/
def wrapper (L : Layout) (a : Input) : ℕ :=
  34*a.S + 5*a.n + 5*(L.coordinate.degree+L.slotPoly.degree) + 16*(seeded a).length + 512

def dispatchNeed : Need :=
  fun L => ⟨4095 + 5*(L.coordinate.degree+L.slotPoly.degree), 3⟩

theorem wrapper_bound (L : Layout) (a : Input) :
    2*(enterOps+leaveOps)+8+wrapper L a ≤ (dispatchNeed L).atInput a := by
  have one : 1 ≤ a.X^3 := Nat.one_le_pow 3 _ a.positive
  have n : a.n ≤ a.X := by change _ ≤ a.n+a.S+1; omega
  have s : a.S ≤ a.X := by change _ ≤ a.n+a.S+1; omega
  have cube : a.n^4*a.S ≤ a.X^3 := by
    calc
      _ = (a.n*a.n)^2*a.S := by ring
      _ ≤ a.X^2*a.X := Nat.mul_le_mul (Nat.pow_le_pow_left ((Amplify.square_le_size a).trans s) _) s
      _ = _ := by rw [← pow_succ]
  have seed := (Amplify.seeded_length_bound a).trans (Nat.mul_le_mul_left 136 cube)
  have cx := Nat.le_self_pow (by decide : 3 ≠ 0) a.X
  have hd := Nat.le_mul_of_pos_right (5*(L.coordinate.degree+L.slotPoly.degree)) one
  change _ ≤ (4095 + 5*(L.coordinate.degree+L.slotPoly.degree) + 1)*a.X^3
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  unfold wrapper enterOps leaveOps
  omega

theorem fees (p : Prices) (a : Input) (paid : Covers p dispatchNeed) :
    2*p.callback.atInput a +
      (2*(enterOps+leaveOps)+6+wrapper p.layout a) ≤ p.dispatchFee a ∧
    (a.n + 2)*p.roundFee a + p.callback.atInput a +
      (2*(enterOps+leaveOps)+8+wrapper p.layout a) ≤ p.dispatchFee a :=
  p.dispatchFee_covers_both_branches a ((wrapper_bound _ _).trans (paid a))

end LinftySVP.Layered.Enumeration.Impl.Dispatch
