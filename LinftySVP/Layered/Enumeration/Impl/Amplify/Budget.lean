import LinftySVP.Layered.Enumeration.Impl.Amplify.Count
import LinftySVP.Layered.Enumeration.Impl.Amplify.PayloadLength

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm LinftySVP.Layered.Main

/-- Per-round parent code, two enter/leave pairs and the loop control. -/
def iterationGlue (a : Input) : ℕ := 8*(seeded a).length+200

def amplifyNeed : Need := fun _ => ⟨32767, 4⟩

theorem glue_bound (a : Input) (L : Layout) :
    4 + (a.n + 1) * iterationGlue a + 68 ≤ (amplifyNeed L).atInput a := by
  have sq := square_le_size a
  have hn := a.valid.1
  have one : 1 ≤ a.n^4*a.S := Nat.mul_pos (Nat.pow_pos hn) ((Nat.mul_pos hn hn).trans_le sq)
  have hd := seeded_length_bound a
  have glue : iterationGlue a ≤ 1288*(a.n^4*a.S) := by unfold iterationGlue; omega
  have rounds : a.n + 1 ≤ 2*(a.n*a.n) := by
    have := Nat.le_mul_of_pos_right a.n hn
    omega
  have mul := Nat.mul_le_mul rounds glue
  have pow : (a.n*a.n)^3*a.S ≤ a.X^4 := by
    rw [pow_succ a.X 3]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (sq.trans (by change a.S ≤ a.n+a.S+1; omega)) _)
      (by change a.S ≤ a.n+a.S+1; omega)
  have eqn : 2*(a.n*a.n) * (1288*(a.n^4*a.S)) = 2576*((a.n*a.n)^3*a.S) := by ring
  rw [eqn] at mul
  have x := Nat.one_le_pow 4 _ a.positive
  change _ ≤ 32768*a.X^4
  omega

theorem amplifyFee_covers (p : Prices) (a : Input) (paid : Covers p amplifyNeed) :
    4 + (a.n + 1) * (p.roundFee a + iterationGlue a) + 68 ≤
      (a.n + 2)*p.roundFee a := by
  have h := (glue_bound a p.layout).trans (paid a)
  have le : p.callback.atInput a ≤ p.roundFee a := Nat.le_add_left .. 
  rw [Nat.mul_add, show (a.n + 2)*p.roundFee a = (a.n + 1)*p.roundFee a + p.roundFee a from Nat.succ_mul ..]
  omega

end LinftySVP.Layered.Enumeration.Impl.Amplify
