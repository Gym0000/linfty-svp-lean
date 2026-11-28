import LinftySVP.Layered.Impl.ReduceBasis.MVBasicLLLStartDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightResult

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit ArrayKernel C5 SlideSteps FasterSVP.GDD26
open private Height.entry from LinftySVP.Layered.Impl.ReduceBasis.MVGramCall

private theorem canonical_entry {m d p} (B : Mat m d) (hp : 257<p) {u : Memory}
    (s : Gram.Static p m d (parked u)) (matrix : ∀ i j, Rational.Pair u (p+2*(i.val*d+j.val)) (B i j)) :
    Represents ((Gram.layout p m d hp).store (Gram.headers p m d) (Gram.stage B 0).grid) u := by
  rw [←show Gram.Data.start B=Gram.stage B 0 from by simp [Gram.Data.start,Gram.stage]]
  have fromPark := Height.entry B hp matrix
  apply fun i z h => fromPark i z (headers_inc (Gram.layout p m d hp) (Gram.Data.start B).grid ?_ i z h)
  intro i z hit
  fin_cases i <;> simp [Gram.headers] at hit <;> subst z <;>
    first | exact s.n | exact s.rank | exact (by exact_mod_cast s.stride) |
      exact s.zero | exact s.basis | exact s.star | exact s.square | exact s.vec | exact s.q | exact s.t | exact s.two

def gramTop (p m d : ℕ) := Gram.limit p m d+m+2*d+257
def gramWidthBound {m d} (B : Mat m d) (p : ℕ) :=
  let W := SlideGramSize.gramWidth B
  (gramTop p m d).size+(1+m*(2*W+1))+(3*W+2)

/-- Uniform in every unrelated caller port, including ports with arbitrarily
wide saved values. The step bound, workspace and operand bound all belong to
the same application of the physical Gram table. -/
theorem gram_run {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) (full : FullColRank B)
    (w : Window) (room : gramTop p m d ≤ w.hi) (wide : gramWidthBound B p ≤ (w.env 0).width)
    (a : Memory) (s : Gram.Static p m d (parked a))
    (matrix : ∀ i j, Rational.Pair a (p+2*(i.val*d+j.val)) (B i j)) :
    ∃ b k, Steps w Gram.code a b k ∧ k ≤ Kern.gramSteps m d (SlideGramSize.gramWidth B) ∧
      SameOutside (gramArea p m d) a b ∧ ∀ j : Fin d, Rational.Pair b (Gram.baseS p m d+2*j.val) (gsSq B j) := by
  let T := gramTop p m d
  let X := gramWidthBound B p
  let W := SlideGramSize.gramWidth B
  let l := Gram.layout p m d hp
  let h := Gram.headers p m d
  have head : Kern.HeadOK T h := by
    intro i z hit
    change Gram.headers p m d i=some z at hit
    unfold Gram.headers at hit
    split at hit <;> simp only [Option.some.injEq,reduceCtorEq] at hit <;> subst z <;>
      refine ⟨_,rfl,?_⟩ <;>
      simp only [T,gramTop,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG] <;> omega
  have env : Kern.Env T X l h := by
    have cap : SlideLLL.headerTop h ≤ T := by
      apply Finset.sup_le
      intro i _
      cases val : h i with
      | none => simp [val]
      | some z =>
        obtain ⟨n,rfl,le⟩ := head i z val
        simpa [val] using le
    have pos : SlideLLL.NaturalHeaders h := by
      intro i z hit; obtain ⟨n,rfl,_⟩ := head i z hit; positivity
    apply SlideLLL.gramBudget hp _ h pos cap
    all_goals dsimp only [T,X,gramTop,gramWidthBound]; omega
  have one : 1≤W := by
    dsimp only [W,SlideGramSize.gramWidth]; have a := Nat.one_le_pow 2 (C5.width B+2) (by omega); omega
  have sizes : Kern.Widths m W X := by
    refine ⟨one,?_,?_,?_,?_⟩ <;> change _ ≤ (gramTop p m d).size+(1+m*(2*W+1))+(3*W+2) <;> omega
  have run := Kern.tableB env sizes (Gram.Static.initial p m d) B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    (SlideGramSize.gramOperands B full) (by dsimp only [T,gramTop]; omega)
    (by dsimp only [T,gramTop]; omega) (by dsimp only [T,gramTop]; omega)
  obtain ⟨b,k,path,pay,_⟩ := run.run w room wide a (canonical_entry B hp s matrix)
  obtain ⟨v,actual,frame,vals⟩ := gram_path B p hp a s matrix
  exact ⟨b,k,path,pay,actual.memory path ▸ frame,actual.memory path ▸ vals⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
