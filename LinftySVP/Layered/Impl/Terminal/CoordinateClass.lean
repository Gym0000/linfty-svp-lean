import LinftySVP.Layered.Impl.Terminal.CoordinateRead
import LinftySVP.Layered.Impl.Terminal.BranchFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Structured Model Kit Termination Merge

def compareOps : Ops := [.mul 122 115 126,.mul 122 122 Machine.two,.mul 123 125 116,.sub 124 Machine.zero 123,
  .sub 124 124 122,.mul 127 127 Machine.two]
def compareRegs : Finset ℕ := {122,123,124,127}

def classRegs := compareRegs ∪ {124,127,ctl}

theorem compare_coordinate {w : Window} {m : Memory} (x ell : ℚ) (q B M : ℕ)
    (xn : m 115=x.num) (xd : m 116=(x.den : ℤ)) (en : m 125=ell.num) (ed : m 126=(ell.den : ℤ))
    (mask : m 127=(q : ℤ)) (zero : m 240=0) (one : m 241=1) (two : m 242=2)
    (xb : ratFits x B) (eb : ratFits ell B) (mb : bits (q : ℤ) ≤ M) (room : 256 < w.hi)
    (budget : 2*B+3 ≤ (w.env 0).width) (mw : M+2 ≤ (w.env 0).width) :
    ∃ v k, Steps w (.seq (block compareOps) maskTest) m v k ∧ k ≤ 14 ∧ SameOutside classRegs m v ∧
      v 127=((2*q+outsideDigit (2*x.num*ell.den) (ell.num*x.den) : ℕ):ℤ) := by
  let a : ℤ := x.num*ell.den*2
  let b : ℤ := ell.num*x.den
  let tr : List Signed.Line := [.mul 122 115 126 x.num ell.den,.mul 122 122 242 (x.num*ell.den) 2,
    .mul 123 125 116 ell.num x.den,.sub 124 240 123 0 b,.sub 124 124 122 (-b) a,.mul 127 127 242 q 2]
  obtain ⟨xnw,xdw⟩ := xb; obtain ⟨enw,edw⟩ := eb
  have pw := (Random.bits_mul_le x.num (ell.den : ℤ)).trans (show _ ≤ 2*B by omega)
  have aw : bits a ≤ 2*B+2 := (Random.bits_mul_le (x.num*ell.den) 2).trans (by rw [show bits 2=2 by rfl]; omega)
  have bw : bits b ≤ 2*B := (Random.bits_mul_le ell.num (x.den : ℤ)).trans (by omega)
  have neg : bits (-b) ≤ 2*B := by simpa [bits,FasterSVP.RAM.bits] using bw
  have low := Random.bits_sub_le (-b) a (neg.trans (by omega : 2*B ≤ 2*B+2)) aw
  have high := Random.bits_sub_le b a (bw.trans (by omega : 2*B ≤ 2*B+2)) aw
  have q' := Random.bits_mul_le (q : ℤ) 2
  have double : bits ((2*q : ℕ):ℤ) ≤ (w.env 0).width := by
    rw [show ((2*q : ℕ):ℤ)=(q : ℤ)*2 by push_cast; ring]; rw [show bits 2=2 by rfl] at q'; omega
  change addressBits x.den ≤ B at xdw; change addressBits ell.den ≤ B at edw; change addressBits q ≤ M at mb
  have valid : Signed.valid w compareRegs tr m := by
    dsimp only [a,b] at aw bw neg
    simp [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,compareRegs,a,b,xn,xd,en,ed,mask,zero,one,two,show bits 2=2 by rfl,show bits 0=0 by rfl] <;> omega
  obtain ⟨safe,f,eqn⟩ := Signed.trace room valid
  change safeBlock w compareOps m at safe; change writesIn compareRegs compareOps m at f; change evalBlock compareOps m=_ at eqn
  let t := evalBlock compareOps m
  have out : t 122=a ∧ t 123=b ∧ t 124= -b-a ∧ t 127=((2*q : ℕ):ℤ) := by
    dsimp only [t]; rw [eqn]
    simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply,a,b,mul_comm (q : ℤ) 2]
  have keep := evalBlock_frame f
  obtain ⟨v,k,branch,fee,g,res⟩ := mask_choice out.1 out.2.1 out.2.2.1 out.2.2.2 ((keep 241 (by decide)).trans one)
    room (aw.trans (by omega)) (bw.trans (by omega)) (low.trans (by omega)) (high.trans (by omega)) double
  have eq : a=2*x.num*(ell.den : ℤ) := by dsimp [a]; ring
  exact ⟨v,_,(Steps.block _ safe).seq branch,by change 6+k ≤ 14; omega,keep.union_trans (compare_frame branch),eq ▸ res⟩

end LinftySVP.Layered.Main.Impl.Terminal.Label
