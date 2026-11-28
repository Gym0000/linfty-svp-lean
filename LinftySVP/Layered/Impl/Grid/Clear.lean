import LinftySVP.Layered.Impl.Grid.GramRun
import LinftySVP.Layered.Impl.Grid.Layout

namespace LinftySVP.Layered.Main.Impl.Grid.Clear
open Algorithm Structured Model Kit Implementation.MatrixParsing
open private Candidate.fractionWords Candidate.basis_fraction Candidate.matrix_index Candidate.matrix_fraction_val
  Candidate.Coordinates Candidate.Ratio.ofRat Candidate.Ratio.small Candidate.IntegerPreimage.denominator_product
  Candidate.IntegerPreimage.den_product_bound Candidate.IntegerPreimage.scaled_array
  Candidate.IntegerPreimage.cleared Candidate.IntegerPreimage.fraction_coordinates
  Candidate.IntegerPreimage.denCells Candidate.IntegerPreimage.scaleCells Candidate.IntegerPreimage.scaleScratch
  from LinftySVP.Layered.Impl.Candidate

def writes (p n : ℕ) := Finset.Ico 60 66 ∪ ({49,256} ∪ Finset.Ico p (p+n*n))

private theorem stream_eq {n} (A : RationalBasis n) :
    Gamma.InputSize.fractionWords A = Candidate.fractionWords (matrixValues A) :=
  List.cons.inj (Candidate.basis_fraction A) |>.2

private theorem den_eq {n} (A : RationalBasis n) :
    ((matrixValues A).map Rat.den).prod = Prime.Prepare.denominator A := by
  simp [Prime.Prepare.denominator,matrixValues,List.map_flatten,List.prod_flatten,
    List.map_ofFn,List.prod_ofFn,Function.comp_def]

theorem run {w : Window} {m : Memory} {n p q T : ℕ} (A : RationalBasis n)
    (base : m 51=p) (count : m 50=(n*n:ℕ)) (dst : m 43=q)
    (one : m 4=1) (zero : m 5=0) (two : m 6=2) (initial : m 49=1)
    (lo : 257 ≤ p) (sep : p+2*(n*n) ≤ q) (cap : q+n*n ≤ w.hi)
    (read : Layout.Read m p (Gamma.InputSize.fractionWords A))
    (input : ∀ i j, (A i j).num.natAbs ≤ 2^T ∧ (A i j).den ≤ 2^T)
    (fit : T+(n*n)*T+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w Gram.clearBasis m u k ∧ k ≤ 19*(n*n)+11 ∧
      SameOutside (writes q n) m u ∧ u 49=(Prime.Prepare.denominator A:ℤ) ∧
      Products.matrixAt u q (Prime.Prepare.integers A) := by
  let xs := matrixValues A
  let D := Prime.Prepare.denominator A
  let E := (n*n)*T
  have len : xs.length=n*n := matrixValues_length A
  have values : Candidate.Coordinates m p 2 xs :=
    Candidate.IntegerPreimage.fraction_coordinates ((stream_eq A) ▸ read)
  have sm (x : ℚ) (h : x ∈ xs) : Candidate.Ratio.small T (Candidate.Ratio.ofRat x) := by
    change x.num.natAbs ≤ 2^T ∧ x.den ≤ 2^T
    rw [show xs = (List.ofFn (fun i => List.ofFn (A i))).flatten from rfl] at h
    obtain ⟨row,hit,elt⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hit
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp elt
    exact input i j
  have prod : (xs.map Rat.den).prod = D := den_eq A
  have dw : D ≤ 2^E := by
    have h := Candidate.IntegerPreimage.den_product_bound sm
    rwa [len,prod] at h
  have bound : max T E+1 ≤ (w.env 0).width := by dsimp [E]; omega
  obtain ⟨v,i,first,fi,frame,dr⟩ := Candidate.IntegerPreimage.denominator_product (D := 1)
    xs 51 50 base (len ▸ count) (by decide) one zero two initial values lo (by omega) (by omega)
    (fun x h => (sm x h).2) (by rwa [one_mul,prod]) bound
  have den : v 49=(D:ℤ) := by simpa only [one_mul,prod] using dr
  have keep (j : ℕ) (h : j ∉ Candidate.IntegerPreimage.denCells) := frame j h
  have stored : Candidate.Coordinates v p 2 xs := by
    intro j hj
    have keepAt (k : ℕ) (hk : p ≤ k) : v k=m k := keep _ (by simp [Candidate.IntegerPreimage.denCells]; omega)
    exact ⟨(keepAt _ (by omega)).trans (values j hj).1,(keepAt _ (by omega)).trans (values j hj).2⟩
  obtain ⟨u,j,second,fj,rest,out⟩ := Candidate.IntegerPreimage.scaled_array xs 51 43 50
    (by decide) (by decide) (by decide) ((keep 51 (by decide)).trans base) ((keep 43 (by decide)).trans dst)
    ((keep 50 (by decide)).trans (len ▸ count)) ((keep 4 (by decide)).trans one) ((keep 6 (by decide)).trans two)
    ((keep 5 (by decide)).trans zero) den stored lo (by omega) (by omega) sm dw fit
  have ds : Candidate.IntegerPreimage.denCells ⊆ writes q n := by
    intro a ha; simp [Candidate.IntegerPreimage.denCells,writes] at ha ⊢; omega
  have ss : Candidate.IntegerPreimage.scaleCells q xs.length ⊆ writes q n := by
    intro a ha; simp [Candidate.IntegerPreimage.scaleCells,Candidate.IntegerPreimage.scaleScratch,writes,len] at ha ⊢; omega
  refine ⟨u,_,first.seq second,by omega,(frame.mono ds).trans (rest.mono ss),?_,?_⟩
  · exact (rest 49 (by simp [Candidate.IntegerPreimage.scaleCells,Candidate.IntegerPreimage.scaleScratch]; omega)).trans den
  · intro i k
    have idx := Candidate.matrix_index i k
    have line := out (i.val*n+k.val) (by simp [len]; omega)
    rw [List.getElem_map,Candidate.matrix_fraction_val] at line
    simpa [Nat.add_assoc,Prime.Prepare.integers,Candidate.IntegerPreimage.cleared,D] using line

end LinftySVP.Layered.Main.Impl.Grid.Clear
