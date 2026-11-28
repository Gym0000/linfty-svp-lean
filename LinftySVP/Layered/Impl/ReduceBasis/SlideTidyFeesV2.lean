import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyArithmeticV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidy
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost Preprocessing FasterSVP.GDD26

def tidyFee {m d} (B : Mat m d) (U : Change d) :=
  let A := applyChange B U
  let V := LLL.updated A U
  let applyFee := Kern.applySteps m d (width B+width (intMatrixRat U))+SlideLLL.tableFee m d 16
  let reduceFee := Kern.sizeSteps m d (SlideSizeBounds.dataWidth A)+(SlideLLL.tableFee d d (dotFee d (SlideLLL.transformWidth B A))+SlideLLL.tableFee d d 16)
  29+(1+(SlideLLL.widthFee B+1+(applyFee+(SlideLLL.widthFee A+1+(SlideLLL.widthFee (intMatrixRat U).transpose+1+
    (reduceFee+(SlideLLL.widthFee (intMatrixRat V).transpose+1+8)))))))

theorem arrayPaid {p m d} (hp : 257<p) (B : Mat m d) (U : Change d) (full : FullColRank B) (unit : IsUnit U.det) (bg : Store) :
    let l := LLL.layout p m d hp bg
    Within code (l.store (LLL.basicHeaders p m d) (LLL.initialData B U).grid)
      (l.store (outHeaders p m d (costArg B U)) (LLL.onlyU (tidy B U).out)) (tidyFee B U) := by
  intro l
  let e := l
  let A := applyChange B U
  let V := LLL.updated A U
  let b := width B
  let ba := b+width A
  let bau := ba+width (intMatrixRat U)
  obtain ⟨prepare⟩ := LLL.preparePath e (LLL.initialData B U).grid p m d
  obtain ⟨init⟩ := arithPath e (LLL.initialData B U).grid [.lit 60 0] (LLL.headers p m d) (by simp [defined,Arith.ready])
  have nat (t : ℕ) : SlideLLL.NaturalHeaders (sumHeaders p m d t) := by
    intro i z hz; by_cases eq : i=60
    · subst i; simp [sumHeaders] at hz; subst z; positivity
    · exact SlideLLL.headersNat p m d _ _ (by simpa [sumHeaders,eq] using hz)
  have wb := measureBasisPaid (hp := hp) (bg := bg) B U 0
  simp only [Nat.zero_add] at wb
  have applyU := changeBasisPaid (hp := hp) (bg := bg) (sumStatic p m d b) B U (nat _)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have wa := measureBasisPaid (hp := hp) (bg := bg) A U b
  have wu := measureChangePaid (hp := hp) (bg := bg) A U ba
  have reduce := reduceChangePaid (hp := hp) (bg := bg) (sumStatic p m d bau) B A U full rfl (fullColRank_mul_intMatrix B full U unit) (nat _)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have wv := measureChangePaid (hp := hp) (bg := bg) A V bau
  obtain ⟨bill⟩ := finishPath (p := p) e (LLL.initialData A V).grid (costArg B U)
  rw [model]
  let last := bill.weaken (LLL.returnU hp bg (LLL.initialData A V) V (fun _ _ => rfl))
  have setup := Within.ofStraight ⟨prepare⟩ (show SlideStraightCost.price LLL.prepare=some 29 from rfl)
  have startP := Within.ofStraight ⟨init⟩ (show SlideStraightCost.price start=some 1 from rfl)
  have endP := Within.ofStraight ⟨last⟩ (show SlideStraightCost.price finishCode=some 8 from rfl)
  exact setup.seq (startP.seq (wb.seq (applyU.seq (wa.seq (wu.seq (reduce.seq (wv.seq endP)))))))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidy
