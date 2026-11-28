import LinftySVP.Layered.Impl.ReduceBasis.SlideSizeOperandsV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLStartChargesV2
import LinftySVP.Layered.Impl.ReduceBasis.KernBlock

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 Kern SlideArrayCost LLL Preprocessing FasterSVP.GDD26

open private C5.leftCoordinates C5.coordinates_left from LinftySVP.Layered.Proofs.C5.Cost
open private SlideGramSize.ofLength from LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2

theorem sizePassPaid {p m d h} (hp : 257<p) (bg : Store) (st : Static p m d h)
    (A : Mat m d) (U : Change d) (full : FullColRank A) (pos : NaturalHeaders h)
    (fc : Gram.Free Gram.cols h) (prior : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h) :
    let l := LLL.layout p m d hp bg
    Within SizePass.code (l.store h (initialData A U).grid) (l.store h (sizedData A U).grid)
      (sizeSteps m d (SlideSizeBounds.dataWidth A)) := by
  intro l
  let W := SlideSizeBounds.dataWidth A
  let T := headerTop h+SizePass.limit p m d+m+d+257
  let X := T.size+(1+m*(2*W+1))+(3*W+2)
  have one : 1 ≤ W := by
    dsimp only [W,SlideSizeBounds.dataWidth]
    omega
  have wd : Widths m W X := by refine ⟨one,?_,?_,?_,?_⟩ <;> dsimp only [X] <;> omega
  have env (rest : Store) : Env T X (SizePass.layout p m d hp rest) h := by
    have base := Kern.sizeEnv (m := m) (d := d) (cut := 0) hp rest (T := T) (X := X) (by dsimp only [T]; omega) (Nat.zero_le _)
      (by dsimp only [X]; omega)
    exact ⟨naturalHead pos (by dsimp only [T]; omega),base.lay,base.hT,base.hX⟩
  have bound : Gram.limit p m d ≤ T := by
    dsimp only [T,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC]; omega
  have mT : m ≤ T := by dsimp only [T]; omega
  have dT : d ≤ T := by dsimp only [T]; omega
  have SW := SlideSizeBounds.sizeOperands A full 0
  have go : BPath T X SizePass.code (l.store h (initialData A U).grid) (l.store h (sizedData A U).grid)
      (sizeSteps m d W) := by
    apply liftLeftB (SizePass.layout p m d hp (fun _ => none)) (auxLayout p m d hp bg) (LLL.separated hp bg) (initialData A U).aux
    intro rest
    let E := env rest
    have gram := liftB rest (SizePass.stage A 0 0) (S := Kern.gramSteps m d W) (by
      intro extra
      change BRow T X _ h Gram.code (Gram.Data.start A).grid (Gram.stage A d).grid (Kern.gramSteps m d W)
      rw [show Gram.Data.start A=Gram.stage A 0 by simp [Gram.Data.start,Gram.stage]]
      exact tableB (E.gram extra) wd st.toStatic A fc prior fr SW.gram bound mT dT)
    exact gram.seq (fromCacheB E wd st.toSize A fc prior.1 fr SW bound mT dT (Nat.zero_le _))
  obtain ⟨path,priced⟩ := go
  exact ⟨path,priced.steps⟩

def transformWidth {m d} (B A : Mat m d) :=
  6*(SlideGramSize.inverseWidth d (C5.width B+C5.width B+m)+C5.width B+d+C5.width A+m)+3+SlideSizeBounds.dataWidth A

theorem transformWidths {m d} (B A : Mat m d) (U : Change d) (full : FullColRank B)
    (work : A=C5.applyChange B U) (aFull : FullColRank A) :
    let W := transformWidth B A
    (∀ i j, Rational.Width (U i j:ℚ) W) ∧ (∀ i j, Rational.Width (sizeReductionChange A 0 i j:ℚ) W) := by
  intro W
  have b := SlideGramSize.Common.input B
  have a := SlideGramSize.Common.input A
  have same : intMatrixRat U=C5.leftCoordinates B*A := by
    rw [work,C5.applyChange_eq,←Matrix.mul_assoc,C5.coordinates_left B full,Matrix.one_mul]
  have bitsU := (((b.transpose.mul b).inv.mul b.transpose).mul a)
  have SW := SlideSizeBounds.sizeOperands A aFull 0
  have one : 1 ≤ SlideSizeBounds.dataWidth A := by unfold SlideSizeBounds.dataWidth; omega
  constructor
  · intro i j
    change Rational.Width (intMatrixRat U i j) W
    rw [same]
    exact SlideGramSize.ofLength _ ((bitsU.entry i j).trans (Nat.le_add_right ..))
  · intro i j
    have z := SW.corr j i
    have high : SlideSizeBounds.dataWidth A ≤ W := Nat.le_add_left .. 
    by_cases eq : i=j
    · subst i
      have zero := suffixCorrections_supported A 0 j j le_rfl
      have entry : sizeReductionChange A 0 j j=1 := by simp [sizeReductionChange,zero]
      rw [entry,Int.cast_one]
      exact ⟨one.trans high,one.trans high⟩
    · have entry : sizeReductionChange A 0 i j= -suffixCorrections A 0 j i := by simp [sizeReductionChange,Matrix.one_apply,eq]
      rw [entry]; refine ⟨?_,?_⟩
      · rw [Rat.num_intCast]
        change (-(suffixCorrections A 0 j i)).natAbs.size ≤ _
        rw [Int.natAbs_neg]; exact z.trans high
      · rw [Rat.den_intCast]; exact one.trans high

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
