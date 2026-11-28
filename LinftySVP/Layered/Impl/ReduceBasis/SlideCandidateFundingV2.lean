import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideTourVisitV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideSquareFeesV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTour
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26

private theorem squareActual {m d} (l : Tables m d) (B : Mat m d) (second : Bool) (rank : FullColRank B) :
    SlideBudget.actual (squarePath l B second) ≤ SlideGram.squaresFee B := by
  apply (SlideBudget.paid_iff (squarePath l B second) _).mp
  cases second
  all_goals
    apply SlideGram.squaresFramePaid _ _ _ _ _ _ _ l.high (by tour_layout l)
    · exact ⟨⟨by tour_layout l,Or.inr (by tour_layout l)⟩,by tour_layout l⟩
    · exact ⟨⟨by tour_layout l,Or.inr (by tour_layout l)⟩,by tour_layout l⟩
    · exact rank
    · decide
    · decide

private def squareBound (m s : ℕ) := SlideFrameCopy.copyFee (2*(m*m))+
  ((38+(Kern.gramSteps m m (1024*(s+2)^2)+0))+(3+(10+((3+(3+(3+(SlideCopy.stepFee (2*m)+0))))+0))))

private theorem squareFits {m s : ℕ} (room : 5*m+8 ≤ s) : squareBound m s ≤ 4*(s+2)^8 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le room
  simp only [squareBound,SlideFrameCopy.copyFee,SlideCopy.stepFee,Kern.gramSteps,Kern.columnSteps,Kern.projSteps,
    Kern.axpySteps,Kern.coefSteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  ring_nf; omega

theorem squareFunded {m d} (l : Tables m d) (B : Mat m d) (second : Bool) (ad : SlideOracleV2.Admissible B) :
    SlideBudget.actual (squarePath l B second) ≤ 4*(C5.width B+2)^8 := by
  apply (squareActual l B second ad.independent).trans
  apply le_trans _ (squareFits (widthRoom B ad))
  dsimp only [SlideGram.squaresFee,squareBound,SlideFrameCopy.copyFee,SlideCopy.stepFee,SlideGramSize.gramWidth,
    Kern.gramSteps,Kern.columnSteps,Kern.projSteps,Kern.axpySteps,Kern.coefSteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  have dim := ad.columns_le_rows
  gcongr

private theorem prodActual {m d} (l : Tables m d) (B : Mat m d) (U : Change d) (second : Bool) :
    SlideBudget.actual (productPath l B U second) ≤ applyFee m d (width B+width (intMatrixRat U)) := by
  apply (SlideBudget.paid_iff (productPath l B U second) _).mp
  cases second <;> exact paidApplyFrame _ 0 1 2 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) B U

/-- Price both real candidate products and both GS tables, without charging the
same move reserve twice. The candidate flag, copy and oneTour invocation are included. -/
theorem candidateFunded {m d} (B : Mat m d) (P Q : Change d) (l : Tables m d) (ad : SlideOracleV2.Admissible B)
    (up : IsUnit P.det) (uq : IsUnit Q.det) (a b : ℕ)
    (inP : width B+width (intMatrixRat P) ≤ a) (outQ : width (intMatrixRat Q) ≤ b) :
    let X := C5.applyChange B P
    let Y := C5.applyChange B Q
    let W := width X+width Y
    664+candidateFee l B P Q ≤ 8*(a+2)^8+8*(b+2)^8+arithmeticFee W := by
  intro X Y W
  have ax : SlideOracleV2.Admissible X := ⟨ad.positive,ad.columns_le_rows,fullColRank_mul_intMatrix B ad.independent P up⟩
  have ay : SlideOracleV2.Admissible Y := ⟨ad.positive,ad.columns_le_rows,fullColRank_mul_intMatrix B ad.independent Q uq⟩
  have dim := SlideLLL.dimCharge B
  have wB := widthRoom B ad
  have ma : m ≤ a := by omega
  have da : d ≤ a := by omega
  have hi : 6 ≤ a := by omega
  have p := (prodActual l B P false).trans (SlideShort.applyFee_polynomial ma da inP)
  have q := (prodActual l B Q true).trans (productFromTwo ma da (Nat.add_le_add (by omega : width B ≤ a) outQ) hi)
  have t1 := squareFunded l X false ax
  have t2 := squareFunded l Y true ay
  have xW : width X+2 ≤ W+2 := by dsimp only [W]; omega
  have yW : width Y+2 ≤ W+2 := by dsimp only [W]; omega
  have g1 := t1.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left xW 8))
  have g2 := t2.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left yW 8))
  have charge : meterFee l X Y ≤ 33+2*(100*(W+2)^3) := meterBound _ W 2
    (by simp [compareMeters,Meter.amount,W]) (by simp [compareMeters])
  have enough (s : ℕ) (big : 6 ≤ s) : 500*(s+2)^4 ≤ 4*(s+2)^8 ∧
      664+33+2*(100*(s+2)^3)+(39+(25+10*(2*(s*s))))+8*(s+2)^8 ≤ 64*(s+2)^8 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le big
    constructor <;> ring_nf <;> omega
  have payA := p.trans (enough a hi).1
  have hdim := ad.columns_le_rows
  have xbig := widthRoom X ax
  have wl : 6 ≤ W := by omega
  have dll : d ≤ W := by omega
  have dd := Nat.mul_le_mul dll dll
  have pay := (enough W wl).2
  change 664+(SlideBudget.actual (productPath l B P false)+(SlideBudget.actual (productPath l B Q true)+
    (meterFee l X Y+(SlideBudget.actual (squarePath l X false)+(SlideBudget.actual (squarePath l Y true)+selectFee d))))) ≤ 
    8*(a+2)^8+8*(b+2)^8+64*(W+2)^8
  dsimp only [selectFee,SlideFrameCopy.copyFee]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTour
