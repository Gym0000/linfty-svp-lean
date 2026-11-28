import LinftySVP.Layered.Impl.Terminal.CoordinateBounds
import LinftySVP.Layered.Impl.Terminal.CoordinateMask
import LinftySVP.Layered.Impl.Merge.Signed

namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Structured Model Kit Termination Merge

def readOps : Ops := [.load 115 110,.add 116 110 Machine.one,.load 116 116,.load 117 111,.add 118 111 Machine.one,.load 118 118,.load 119 112]
def readRegs : Finset ℕ := {115,116,117,118,119}

structure Operands (x z : ℚ) (c : ℤ) (m : Memory) : Prop where
  xn : m 115=x.num
  xd : m 116=(x.den : ℤ)
  zn : m 117=z.num
  zd : m 118=(z.den : ℤ)
  coef : m 119=c

theorem read_coordinate {w : Window} {m : Memory} (px pz pc : ℕ) (x z : ℚ) (c : ℤ)
    (xp : m 110=px) (zp : m 111=pz) (cp : m 112=pc) (one : m 241=1)
    (xl : 256 < px) (zl : 256 < pz) (cl : 256 < pc) (xr : px+1 < w.hi) (zr : pz+1 < w.hi) (cr : pc < w.hi)
    (xn : m px=x.num) (xd : m (px+1)=(x.den : ℤ)) (zn : m pz=z.num) (zd : m (pz+1)=(z.den : ℤ)) (cf : m pc=c)
    (xb : ratFits x (w.env 0).width) (zb : ratFits z (w.env 0).width) (cb : bits c ≤ (w.env 0).width) :
    let v := evalBlock readOps m
    Steps w (block readOps) m v 7 ∧ SameOutside readRegs m v ∧ Operands x z c v := by
  let tr : List Signed.Line := [.load 115 110 px x.num,.add 116 110 241 px 1,.load 116 116 (px+1) x.den,
    .load 117 111 pz z.num,.add 118 111 241 pz 1,.load 118 118 (pz+1) z.den,.load 119 112 pc c]
  have px₀ : addressBits px ≤ (w.env 0).width := Rank.address_word w (by omega)
  have pz₀ : addressBits pz ≤ (w.env 0).width := Rank.address_word w (by omega)
  have on : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  obtain ⟨x₁,x₂⟩ := xb; obtain ⟨z₁,z₂⟩ := zb
  change addressBits x.den ≤ _ at x₂; change addressBits z.den ≤ _ at z₂
  have valid : Signed.valid w readRegs tr m := by
    simp (disch := omega) [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,readRegs,xp,zp,cp,one,xn,xd,zn,zd,cf,x₁,x₂,z₁,z₂,cb,px₀,pz₀,on] <;> omega
  obtain ⟨safe,f,eqn⟩ := Signed.trace (by omega) valid
  change safeBlock w readOps m at safe
  change writesIn readRegs readOps m at f
  change evalBlock readOps m=_ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame f,?_⟩
  rw [eqn]; constructor <;> simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Finsupp.update_apply]

end LinftySVP.Layered.Main.Impl.Terminal.Label
