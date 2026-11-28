import LinftySVP.Layered.Impl.Build.RightWire
import LinftySVP.Layered.Impl.Build.PageTrace

/-! The three denominator scans run on this basis, this shift and this parent
offset. Scaling the matrix uses C9's actual source register 187. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit Candidate Merge.Words
open private Candidate.Coordinates Candidate.Coordinates.keep Candidate.Path Candidate.ReadWords
  Candidate.IntegerPreimage.multiplyDenominators Candidate.IntegerPreimage.denominator_product
  Candidate.IntegerPreimage.denCells Candidate.IntegerPreimage.den_positive
  Candidate.IntegerPreimage.scaleArray Candidate.IntegerPreimage.scaleCells Candidate.IntegerPreimage.scaleScratch
  Candidate.IntegerPreimage.scaleItem Candidate.IntegerPreimage.ScaleState Candidate.IntegerPreimage.scale_loop
  Candidate.IntegerPreimage.move Candidate.IntegerPreimage.cleared Candidate.Ratio Candidate.Ratio.ofRat
  Candidate.Ratio.small from LinftySVP.Layered.Impl.Candidate

abbrev Pairs (m : Memory) (p : ℕ) (xs : List ℚ) := Candidate.Coordinates m p 2 xs
def denProduct (xs : List ℚ) := (xs.map Rat.den).prod
abbrev scans := Candidate.IntegerPreimage.denCells
abbrev denominatorScan := Candidate.IntegerPreimage.multiplyDenominators

private theorem pairs_kept {m u p xs} (read : Pairs m p xs) (lo : 257 ≤ p) (fr : SameOutside scans m u) :
    Pairs u p xs := Candidate.Coordinates.keep read fr (by intro i _; simp [scans,Candidate.IntegerPreimage.denCells]; omega)

theorem denominator_scans {m : Memory} {w : Window} (A v c : List ℚ) (p l r T E : ℕ)
    (lp : 257 ≤ p) (ll : 257 ≤ l) (lr : 257 ≤ r)
    (ar : p+2*A.length ≤ w.hi) (vr : l+2*v.length ≤ w.hi) (cr : r+2*c.length ≤ w.hi)
    (ap : m 187 = p) (vp : m 178 = l) (cp : m 160 = r)
    (matrixSize : m 50 = A.length) (dim : m 40 = v.length) (sameLen : c.length = v.length)
    (one : m 4 = 1) (zero : m 5 = 0) (two : m 6 = 2) (seed : m 49 = 1)
    (aa : Pairs m p A) (vv : Pairs m l v) (cc : Pairs m r c)
    (widthA : ∀ q ∈ A, q.den ≤ 2^T) (widthV : ∀ q ∈ v, q.den ≤ 2^T) (widthC : ∀ q ∈ c, q.den ≤ 2^T)
    (cap : denProduct A*denProduct v*denProduct c ≤ 2^E) (width : max T E+1 ≤ (w.env 0).width) :
    ∃ u j v' j' z j'', Steps w (denominatorScan 187 50) m u j ∧ Steps w (denominatorScan 178 40) u v' j' ∧
      Steps w (denominatorScan 160 40) v' z j'' ∧ j+j'+j'' ≤ 7*(A.length+v.length+c.length)+15 ∧
      SameOutside scans m z ∧ z 49 = ((denProduct A*denProduct v*denProduct c : ℕ) : ℤ) := by
  have pv : 0 < denProduct v := Candidate.IntegerPreimage.den_positive _
  have pc : 0 < denProduct c := Candidate.IntegerPreimage.den_positive _
  have av : denProduct A*denProduct v ≤ 2^E := (Nat.le_mul_of_pos_right _ pc).trans cap
  have a : denProduct A ≤ 2^E := (Nat.le_mul_of_pos_right _ pv).trans av
  obtain ⟨u,j,run,hj,fr,factor⟩ := Candidate.IntegerPreimage.denominator_product (w := w) (D := 1) A 187 50 ap matrixSize
    (by decide) one zero two seed aa lp ar (by omega) widthA (by simpa only [Nat.one_mul,denProduct] using a) width
  have dA : u 49 = denProduct A := by simpa only [Nat.one_mul,denProduct] using factor
  obtain ⟨b,k,runV,hk,fb,factorV⟩ := Candidate.IntegerPreimage.denominator_product (w := w) v 178 40
    ((fr 178 (by decide)).trans vp) ((fr 40 (by decide)).trans dim) (by decide)
    ((fr 4 (by decide)).trans one) ((fr 5 (by decide)).trans zero) ((fr 6 (by decide)).trans two)
    dA (pairs_kept vv ll fr) ll vr (by omega) widthV av width
  have f := fr.trans fb
  obtain ⟨z,e,runC,he,fc,factorC⟩ := Candidate.IntegerPreimage.denominator_product (w := w) c 160 40
    ((f 160 (by decide)).trans cp) (sameLen ▸ (f 40 (by decide)).trans dim) (by decide)
    ((f 4 (by decide)).trans one) ((f 5 (by decide)).trans zero) ((f 6 (by decide)).trans two)
    factorV (pairs_kept cc lr f) lr cr (by omega) widthC cap width
  exact ⟨u,j,b,k,z,e,run,runV,runC,by omega,f.trans fc,factorC⟩

abbrev clearedWord := Candidate.IntegerPreimage.cleared
abbrev matrixWrites := Candidate.IntegerPreimage.scaleCells
abbrev scaleMatrix := Candidate.IntegerPreimage.scaleArray 187 43 50
abbrev smallPair (q : ℚ) (T : ℕ) := Candidate.Ratio.small T (Candidate.Ratio.ofRat q)

theorem scale_matrix {w : Window} {m : Memory} (xs : List ℚ) (p q D T E : ℕ)
    (src : m 187 = p) (dst : m 43 = q) (len : m 50 = xs.length) (one : m 4 = 1)
    (two : m 6 = 2) (zero : m 5 = 0) (den : m 49 = D)
    (read : Pairs m p xs) (lo : 257 ≤ p) (sep : p+2*xs.length ≤ q) (room : q+xs.length ≤ w.hi)
    (each : ∀ z ∈ xs, smallPair z T) (dw : D ≤ 2^E) (width : T+E+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w scaleMatrix m u k ∧ k ≤ 12*xs.length+6 ∧ SameOutside (matrixWrites q xs.length) m u ∧
      Candidate.ReadWords u q (xs.map (clearedWord D)) := by
  let tr : List Instruction := [.add 60 187 5 p 0,.add 61 43 5 q 0,.add 62 50 5 xs.length 0]
  have ok : PageTrace.check w Candidate.IntegerPreimage.scaleScratch tr (PageTrace.initial m) := by
    simp [tr,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,Instruction.dest,Instruction.value,
      PageTrace.initial,Candidate.IntegerPreimage.scaleScratch,src,dst,len,zero] <;> (repeat' apply And.intro) <;> omega
  obtain ⟨first,fi,out⟩ := PageTrace.run (by change 256 < _; omega) ok
  let v := evalBlock (tr.map Instruction.op) m
  have ready : Candidate.IntegerPreimage.ScaleState p q xs.length D v :=
    ⟨out.1 60,out.1 61,out.1 62,(fi 49 (by decide)).trans den,(fi 4 (by decide)).trans one,(fi 6 (by decide)).trans two⟩
  have input := Candidate.Coordinates.keep read fi (by intro i hi; simp [Candidate.IntegerPreimage.scaleScratch]; omega)
  obtain ⟨z,j,loop,paid,fz,res⟩ := Candidate.IntegerPreimage.scale_loop xs ready input lo (by omega) sep room each dw width
  exact ⟨z,_,first.seq loop,by change 3+j ≤ _; omega,(fi.mono Finset.subset_union_left).trans fz,res⟩

end LinftySVP.Layered.Main.Impl.Build.RightCore
