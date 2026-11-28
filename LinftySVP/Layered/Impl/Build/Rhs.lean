import LinftySVP.Layered.Impl.Build.Denominators
import LinftySVP.Layered.Impl.Build.SignedTrace

/-! Clear both rational offsets with the same positive integer and write their
difference into the right-hand side of the Gram solve. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit Merge.Signed
open private Controller.rhsStep from LinftySVP.Layered.Impl.Build.RightWire
open private Candidate.IntegerPreimage.counted Candidate.Path Candidate.IntegerPreimage.cleared
  from LinftySVP.Layered.Impl.Candidate

def difference (D : ℕ) (a b : ℚ) := clearedWord D a - clearedWord D b
def rhsCells (p n : ℕ) := Finset.Ico 194 203 ∪ {256} ∪ Finset.Ico p (p+n)

structure PairBound (w : Window) (D : ℕ) (v : ℚ) : Prop where
  num : bits v.num ≤ (w.env 0).width
  den : bits (v.den : ℤ) ≤ (w.env 0).width
  quotient : bits ((D : ℤ)/(v.den : ℤ)) ≤ (w.env 0).width
  scaled : bits (v.num*((D : ℤ)/(v.den : ℤ))) ≤ (w.env 0).width

structure RhsRegs (p q o k D : ℕ) (m : Memory) : Prop where
  lhs : m 194 = p
  rhs : m 195 = q
  out : m 196 = o
  count : m 197 = k
  denom : m 186 = D
  one : m 150 = 1
  two : m 153 = 2

def rhsCode := block Controller.rhsStep

theorem rhs_item {w : Window} {m : Memory} (p q o k D : ℕ) (a b : ℚ)
    (reg : RhsRegs p q o (k+1) D m) (lo : 257 ≤ p) (lq : 257 ≤ q) (low : 257 ≤ o)
    (hp : p+2 ≤ w.hi) (hq : q+2 ≤ w.hi) (ho : o+1 ≤ w.hi) (hk : k+1 ≤ w.hi)
    (an : m p = a.num) (ad : m (p+1) = a.den) (bn : m q = b.num) (bd : m (q+1) = b.den)
    (wa : PairBound w D a) (wb : PairBound w D b) (d : bits (D : ℤ) ≤ (w.env 0).width)
    (diff : bits (difference D a b) ≤ (w.env 0).width) :
    ∃ u, Steps w rhsCode m u 16 ∧ SameOutside (insert o (Finset.Ico 194 203)) m u ∧
      RhsRegs (p+2) (q+2) (o+1) k D u ∧ u o = difference D a b := by
  let x := a.num*((D : ℤ)/(a.den : ℤ))
  let y := b.num*((D : ℤ)/(b.den : ℤ))
  have eqn : x-y = difference D a b := by
    simp only [difference,clearedWord,Candidate.IntegerPreimage.cleared,Int.natCast_ediv,x,y]
  let tr : List Line := [.load 199 194 p a.num,.add 202 194 150 p 1,.load 202 202 (p+1) a.den,
    .div 202 186 202 D a.den,.mul 199 199 202 a.num ((D : ℤ)/a.den),.load 200 195 q b.num,
    .add 202 195 150 q 1,.load 202 202 (q+1) b.den,.div 202 186 202 D b.den,
    .mul 200 200 202 b.num ((D : ℤ)/b.den),.sub 199 199 200 x y,.store 196 199 o (x-y),
    .add 194 194 153 p 2,.add 195 195 153 q 2,.add 196 196 150 o 1,.sub 197 197 150 (k+1 : ℕ) 1]
  have addr (v : ℕ) (hv : v ≤ w.hi) : bits (v : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w hv
  have wp := addr p (by omega)
  have wq := addr q (by omega)
  have wo := addr o (by omega)
  have wk := addr (k+1) hk
  have w1 := addr 1 (by omega)
  have w2 := addr 2 (by omega)
  have aw : bits x ≤ (w.env 0).width := wa.scaled
  have bw : bits y ≤ (w.env 0).width := wb.scaled
  have vw := eqn ▸ diff
  have count := reg.count
  push_cast at wk count
  have ok : SignedTrace.check w (insert o (Finset.Ico 194 203)) tr (PageTrace.initial m) := by
    simp (config := {decide := true}) [tr,SignedTrace.check,SignedTrace.legal,SignedTrace.advance,SignedTrace.destReg,
      Line.add,Line.sub,Line.mul,Line.div,Line.value,Line.dest,Layered.Refines.Arithmetic.eval,PageTrace.initial,
      reg.lhs,reg.rhs,reg.out,count,reg.denom,reg.one,reg.two,an,ad,bn,bd,wa.num,wa.den,wa.quotient,
      wb.num,wb.den,wb.quotient,d,wp,wq,wo,wk,w1,w2] <;> (repeat' apply And.intro) <;>
      first | exact aw | exact bw | exact vw | exact wp | exact wq | exact wo | exact d | exact wa.den |
        exact wb.den | rfl | omega
  obtain ⟨run,fr,record⟩ := SignedTrace.run (by change 256 < _; omega) ok
  let z := evalBlock Controller.rhsStep m
  change PageTrace.Agrees z (SignedTrace.result tr (PageTrace.initial m)) at record
  have read := record.2 o low
  change z o = (if o=o then x-y else m o) at read
  have step : z 197 = ((k+1 : ℕ) : ℤ)-1 := record.1 197
  refine ⟨z,run,fr,⟨?_,?_,?_,by push_cast at step; omega,(record.1 186).trans reg.denom,
    (record.1 150).trans reg.one,(record.1 153).trans reg.two⟩,?_,⟩
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using (show z 194 = (p : ℤ)+2 from record.1 194)
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using (show z 195 = (q : ℤ)+2 from record.1 195)
  · simpa only [Nat.cast_add,Nat.cast_one] using (show z 196 = (o : ℤ)+1 from record.1 196)
  · exact (by simpa only [ite_true] using read : z o = x-y).trans eqn

end LinftySVP.Layered.Main.Impl.Build.RightCore
