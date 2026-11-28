import LinftySVP.Layered.Enumeration.Impl.Radix.Geometry

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open LinftySVP.Layered.Main (Input)
open Main.Impl.Terminal.Directory.Sort (fuel)

def indexOps (n width live : ℕ) := 90 + 18*width + (9*n+17)*live
def compactOps (n live : ℕ) := 40 + (16*n+22)*live

/-- A uniform ceiling uses capacity, while the refinement bills the same
execution using the actual number of live rows. -/
def rowOps (p : Prices) (a : Input) (live : ℕ) :=
  indexOps a.n (p.keyWidth a) live + fuel live (p.keyWidth a) + compactOps a.n live + 1

def radixNeed : Need := fun l => ⟨256*(l.coordinate.coefficient+4),l.coordinate.degree+1⟩

theorem rowOps_mono (p : Prices) (a : Input) : Monotone (rowOps p a) := by
  intro x y h
  have hi := Nat.mul_le_mul_left (9*a.n+17) h
  have hc := Nat.mul_le_mul_left (16*a.n+22) h
  have hs := Nat.mul_le_mul_right (p.keyWidth a)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 29 h) 22)
  unfold rowOps indexOps compactOps fuel
  omega

private theorem weight_le_need (p : Prices) (a : Input) :
    256*(p.keyWidth a+1) ≤ (radixNeed p.layout).atInput a := by
  let c := p.coordinate.coefficient
  let d := p.coordinate.degree
  have dX : 1 ≤ a.X^d := Nat.one_le_pow _ _ a.positive
  have nextX : 1 ≤ a.X^(d+1) := Nat.one_le_pow _ _ a.positive
  have hk : p.keyWidth a ≤ (c+3)*a.X^(d+1) := by
    have base : (c+1)*a.X^d+2 ≤ (c+3)*a.X^d := by
      simp only [show c+3 = c+1+2 by omega, Nat.add_mul, one_mul]
      omega
    calc
      p.keyWidth a ≤ a.X*((c+3)*a.X^d) := Nat.mul_le_mul (by (unfold Input.X; omega)) base
      _ = (c+3)*a.X^(d+1) := by rw [pow_succ]; ring
  have grow : p.keyWidth a+1 ≤ (c+4)*a.X^(d+1) := by
    rw [show c+4 = c+3+1 by omega,Nat.add_mul,one_mul]
    omega
  change 256*(p.keyWidth a+1) ≤ (256*(c+4)+1)*a.X^(d+1)
  apply (Nat.mul_le_mul_left 256 grow).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem rowOps_paid (p : Prices) (a : Input) (live : ℕ) (paid : Covers p radixNeed) :
    rowOps p a live ≤ (live+1)*p.callback.atInput a := by
  apply le_trans _ (Nat.mul_le_mul_left _ ((weight_le_need p a).trans (paid a)))
  let k := p.keyWidth a
  have nle : a.n ≤ k := Nat.le_mul_of_pos_right _ (by omega : 0 < p.coordinate.atInput a+2)
  have kn := Nat.mul_le_mul_right live nle
  change 90 + 18*k + (9*a.n+17)*live + ((29*live+22)*k+24) +
    (40+(16*a.n+22)*live) + 1 ≤ (live+1)*(256*(k+1))
  ring_nf at kn ⊢
  omega

end LinftySVP.Layered.Enumeration.Impl.Radix
