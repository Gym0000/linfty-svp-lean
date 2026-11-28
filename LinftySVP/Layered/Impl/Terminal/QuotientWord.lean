import LinftySVP.Layered.Impl.Terminal.CoordinateBounds
import LinftySVP.Layered.Impl.Terminal.CoordinatePrefix
import LinftySVP.Layered.Impl.Terminal.RecordStore
import LinftySVP.Layered.Impl.Terminal.PreparedCost
import LinftySVP.Layered.Proofs.C5.Cost

namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Structured Model Kit Termination Merge Directory.MatrixFill
open Prime.Prepare (denominator integers)
open private Prime.Prepare.Bird.den_size from LinftySVP.Layered.Impl.Prime.BirdMath
open private C5.bezout_bounded from LinftySVP.Layered.Proofs.C5.Cost

def coeff (a : Input) (j i : Fin a.n) := parity a.n*cofactor (integers a.B) j i
def rawDet (a : Input) (j : Fin a.n) := signed a j none
def scale (a : Input) (j : Fin a.n) := adjustedScale (denominator a.B) (rawDet a j)
def inverse (a : Input) (g : Model.Gamma a.n) (j : Fin a.n) := Nat.gcdA (g.u j) g.p

theorem coefficient_bits (a : Input) (j i : Fin a.n) : bits (coeff a j i) ≤ coefficientBits a := signed_bits a j (some i)
theorem detMagnitude (a : Input) (j : Fin a.n) : (rawDet a j).natAbs=(integers a.B).det.natAbs := by
  simp [rawDet,signed,parity,Int.natAbs_mul,matrix]

theorem scale_bits (a : Input) (j : Fin a.n) : bits (scale a j) ≤ coefficientBits a := by
  have b := Prime.Prepare.Bird.den_size a
  have dim : a.S+1 ≤ magnitude a := by unfold magnitude; omega
  have pow := Nat.le_self_pow (by decide : (2:ℕ)≠0) (magnitude a)
  have ok : (denominator a.B).size ≤ coefficientBits a := by unfold coefficientBits; omega
  unfold scale adjustedScale; split <;> simpa [bits,FasterSVP.RAM.bits] using ok

theorem inverse_bits (a : Input) (g : Model.Gamma a.n) (j : Fin a.n) (small : g.u j < g.p) :
    bits (inverse a g j) ≤ g.p.size := by
  have b := C5.bezout_bounded (g.u j : ℤ) (g.p : ℤ) (M := g.p) (by simpa using small.le) (by simp) (by omega)
  have result : (Nat.gcdA (g.u j) g.p).natAbs ≤ g.p := by simpa [Int.gcdA] using b.1
  exact Nat.size_le_size result

structure Quotients (m : Memory) (num den : ℤ) (p : ℕ) (scale det bez : ℤ) : Prop where
  numerator : m 113=num
  denominator : m 114=den
  modulus : m 134=p
  multiplier : m 135=scale
  determinant : m 136=det
  bezout : m 137=bez

theorem quotient_path {w : Window} {m : Memory} {num den scale det bez : ℤ} {p A B C : ℕ}
    (h : Quotients m num den p scale det bez) (nb : bits num ≤ A) (db : bits den ≤ A) (pb : p.size ≤ B)
    (scaleW : bits scale ≤ C) (detW : bits det ≤ C) (bezW : bits bez ≤ B) (room : 256 < w.hi)
    (width : A+2*B+C+2 ≤ (w.env 0).width) :
    let u := evalBlock keyOps m
    Steps w (block keyOps) m u 6 ∧ SameOutside ({113,114}:Finset ℕ) m u ∧
      u 113=((num*p*scale)/(den*det)*bez)%(p : ℤ) := by
  let N := num*(p : ℤ)*scale
  let D := den*det
  let Q := N/D
  let tr : List Signed.Line := [.mul 113 113 134 num p,.mul 113 113 135 (num*p) scale,.mul 114 114 136 den det,
    .div 113 113 114 N D,.mul 113 113 137 Q bez,.mod 113 113 134 (Q*bez) p]
  have pw : bits (p : ℤ) ≤ B := pb
  have pre := (Random.bits_mul_le num (p : ℤ)).trans (show _ ≤ A+B by omega)
  have big : bits N ≤ A+B+C := (Random.bits_mul_le (num*p) scale).trans (by omega)
  have divW : bits D ≤ A+C := (Random.bits_mul_le den det).trans (by omega)
  have quotient : bits Q ≤ A+B+C := (Implementation.bits_ediv_le _ _).trans big
  have out := (Random.bits_mul_le Q bez).trans (show _ ≤ A+2*B+C by omega)
  obtain ⟨a,b,c,e,f,g⟩ := h
  have pn : addressBits p ≤ B := pb
  have valid : Signed.valid w {113,114} tr m := by
    dsimp only [Q,N,D] at big divW quotient out
    simp [tr,N,D,Q,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,a,b,c,e,f,g] <;> omega
  obtain ⟨safe,fr,eqn⟩ := Signed.trace room valid
  change safeBlock w keyOps m at safe; change writesIn {113,114} keyOps m at fr; change evalBlock keyOps m=_ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [eqn]; simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply,Q,N,D]

theorem label_word (a : Input) {w : Window} {m : Memory} (g : Model.Gamma a.n) (j : Fin a.n) (x z : Vec a.n)
    (p : pivot g.u=some j) (small : g.u j < g.p) (primeW : g.p.size ≤ payloadBits a)
    (xb : ∀ i, ratFits (x i) (payloadBits a)) (zb : ∀ i, ratFits (z i) (payloadBits a)) (room : 256 < w.hi) (wide : stdWidth a ≤ w.width) :
    let sum_ := accumulate (coeff a j) x z
    Quotients m sum_.num sum_.den g.p (scale a j) (rawDet a j).natAbs (inverse a g j) →
      Steps w (block keyOps) m (evalBlock keyOps m) 6 ∧ SameOutside ({113,114}:Finset ℕ) m (evalBlock keyOps m) ∧
        evalBlock keyOps m 113=(Model.label a.B g z x : ℤ) := by
  intro sum_ h
  have all := sum_fits a (coeff a j) x z a.n le_rfl (coefficient_bits a j) xb zb
  rw [sum_full] at all
  have w' : w.width ≤ (w.env 0).width := by simp [Window.env]; omega
  have bound := (row_room a (i := a.n) le_rfl).trans (wide.trans w')
  have det : bits (((rawDet a j).natAbs : ℕ):ℤ) ≤ coefficientBits a := by
    change (signed a j none).natAbs.size ≤ coefficientBits a
    exact signed_bits a j none
  obtain ⟨run,f,val⟩ := quotient_path h all.1 all.2 primeW (scale_bits a j) det ((inverse_bits a g j small).trans primeW) room (by omega)
  have coeffEq : coeff a j = fun i => parity a.n*cofactor (integers a.B) j i := rfl
  exact ⟨run,f,val.trans (by simpa only [sum_,coeffEq,scale,rawDet,signed,matrix,inverse,Nat.cast_mul] using (accumulated_label a g x z j p small).symm)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Label
