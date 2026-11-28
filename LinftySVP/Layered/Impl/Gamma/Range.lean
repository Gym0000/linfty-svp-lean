import LinftySVP.Layered.Impl.Kit

/-! Compute the sampler's modulus and exact rejection width from the
dimension and p read from the packet. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Range

open Algorithm Structured Kit

theorem size_halve {x : ℕ} (hx : 0 < x) : x.size = (x/2).size+1 := by
  have eq := Nat.bit_bodd_div2 x
  calc
    x.size = (Nat.bit x.bodd x.div2).size := congrArg Nat.size eq.symm
    _ = (x/2).size+1 := by rw [Nat.size_bit (by rw [eq]; omega), Nat.div2_val]

theorem clog_eq_size {m : ℕ} (hm : 0 < m) : Nat.clog 2 m = (m-1).size := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.size_le]
  omega

def bitOps : Ops := [.ediv 70 70 73, .add 72 72 9]
def bitCount : Text := .whilePos 70 (block bitOps)
def bitWrites : Finset ℕ := {70,72,ctl}

/-! The accumulator may already contain part of a length sum. -/

def splitRange : Ops := [.sub 75 75 9, .sub 70 75 9, .const 72 0, .const 73 2]

end LinftySVP.Layered.Main.Impl.Gamma.Range
