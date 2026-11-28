import LinftySVP.Layered.Impl.Terminal.CoordinateRead

namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Structured Model Kit Merge

def sumOps : Ops := [.mul 120 115 118,.mul 121 117 116,.sub 120 120 121,.mul 121 116 118,.mul 120 120 119,
  .mul 120 120 114,.mul 113 113 121,.add 113 113 120,.mul 114 114 121]
def sumRegs : Finset ℕ := {113,114,120,121}

theorem coordinate_sum {w : Window} {m : Memory} (r : Fraction) (x z : ℚ) (c : ℤ) (A B C : ℕ)
    (read : Operands x z c m) (num : m 113=r.num) (den : m 114=(r.den : ℤ))
    (rb : r.fits A) (xb : ratFits x B) (zb : ratFits z B) (cb : bits c ≤ C) (room : 256 < w.hi)
    (budget : A+2*B+C+2 ≤ (w.env 0).width) :
    let v := evalBlock sumOps m
    let next := addCoordinate r c x z
    Steps w (block sumOps) m v 9 ∧ SameOutside sumRegs m v ∧ v 113=next.num ∧ v 114=(next.den : ℤ) := by
  let tr : List Signed.Line := [.mul 120 115 118 x.num z.den,.mul 121 117 116 z.num x.den,
    .sub 120 120 121 (x.num*(z.den : ℤ)) (z.num*(x.den : ℤ)),.mul 121 116 118 x.den z.den,
    .mul 120 120 119 (delta x z) c,.mul 120 120 114 (delta x z*c) r.den,.mul 113 113 121 r.num (common x z),
    .add 113 113 120 (r.num*common x z) (delta x z*c*r.den),.mul 114 114 121 r.den (common x z)]
  have cert := products rb cb xb zb
  have p := cert.first; have q := cert.second; have dif := cert.diff; have cd := cert.denominator
  have wc := cert.weighted; have rhs := cert.contribution; have lhs := cert.prior
  obtain ⟨a,b,e,f,g⟩ := read
  obtain ⟨nw,dw⟩ := rb; obtain ⟨xw,xd⟩ := xb; obtain ⟨zw,zd⟩ := zb
  change addressBits x.den ≤ B at xd; change addressBits z.den ≤ B at zd; change addressBits r.den ≤ A at dw
  have valid : Signed.valid w sumRegs tr m := by
    simp only [delta,common] at dif cd wc rhs lhs
    simp [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,sumRegs,delta,common,a,b,e,f,g,num,den] <;> omega
  obtain ⟨safe,fr,eqn⟩ := Signed.trace room valid
  change safeBlock w sumOps m at safe
  change writesIn sumRegs sumOps m at fr
  change evalBlock sumOps m=_ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_,?_⟩ <;> rw [eqn] <;>
    simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,addCoordinate,delta,common]

end LinftySVP.Layered.Main.Impl.Terminal.Label
