import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortCheckedMoves
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortTourMoves
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFinalShort
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedReserveWordLaw

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideMemory SlideShort SlideInner UniformPrepared

namespace ShortBank

/-- All fetched indirect addresses of the original called text are fixed by
the conditioner permutation, on every completion of the actual opening. -/
theorem calledFixed {R} (rb : UniformPreparedSpec.Endpoint R) {m d} (D : Mat m d)
    (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257 < child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    sourceFixed (SlideSelectedV2.called (SlideOracleV2.basicProvider (basic_of_endpoint rb)))
      (Known (openingOut l D)) := by
  intro l
  let k := half d
  let n := bitsOfVolume D k+1
  let s := SlideOracleV2.basicProvider (basic_of_endpoint rb)
  let qs := (C5.slide (@basicMV) D k).calls
  let limit := SlideVisitV2.ceiling s qs
  let top := SlideVisitV2.innerTop s l
  have cap : SlideVisitV2.Bound l limit top := (SlideVisitV2.bounded l limit).mono ((le_max_right ..).trans (le_max_right ..))
  have hist : (C5.slideLoop (@basicMV) D k n 1).calls=qs := by dsimp only [qs]; rw [SlideInner.slideModel]
  have hit : SlideArena.Prefix (emptyLedger.calls++(C5.slideLoop (@basicMV) D k n 1).calls) qs :=
    ⟨[],by simpa only [emptyLedger,List.nil_append,List.append_nil] using hist⟩
  have tours := Tours.measured Moves.all (@basicMV) s (Moves.actualVisits rb D large ad) D l n top cap n 1 emptyLedger hit
  obtain ⟨lo,hk,_⟩ := SlideOracleV2.half_range large
  have loop := Tours.loopFixed (@basicMV) s.code l D n top 1 (Tours.capacity (@basicMV) s D l ad lo hk (basic_exact _))
    (SlideVisitV2.tourCharge (@basicMV) D l) (Tours.visits (@basicMV) s D l ad lo hk (basic_exact _)) tours
  exact calledFixed_of_inner (basic_of_endpoint rb) D large ad child high
    (Call.innerFixed_of_loop (basic_of_endpoint rb) D large ad child high loop)

/-- The source certificate combines the fixed pointers, the actual write
interval, and the charged operands of this same execution. -/
theorem calledAccess {R} (rb : UniformPreparedSpec.Endpoint R) {m d} (D : Mat m d)
    (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257 < child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    sourceAccess (Face.bankArea ∪ Finset.Ico child (shortBudget child D).top) (shortBudget₂ child D).width
      (SlideSelectedV2.called (SlideOracleV2.basicProvider (basic_of_endpoint rb))) (Known (openingOut l D)) :=
  calledAccess_of_fixed (basic_of_endpoint rb) D large ad child high (calledFixed rb D large ad child high)

end ShortBank

/-- The selected machine text uses the same basic code for every endpoint.
The concrete prepared resources discharge the word law internally. -/
theorem shortFuelPhases {R} (rb : UniformPreparedSpec.Endpoint R) {m d} (D : Mat m d)
    (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257 < child) :
    ShortFuelPhases (basic_of_endpoint rb) D child high :=
  ShortBank.shortFuelPhases_of_sourceAccess preparedEndpoint₂ preparedWordLaw₂ D large ad child high
    (ShortBank.calledAccess rb D large ad child high) (ShortBank.suffixAccess rb D large ad child high)

theorem shortFuelPhases₂ {m d} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257 < child) : ShortFuelPhases (basic_of_endpoint preparedEndpoint₂) D child high :=
  shortFuelPhases preparedEndpoint₂ D large ad child high

theorem finalShortPhases : FinalShortPhases preparedEndpoint₂ := by
  intro m d D large ad child high
  exact shortFuelPhases₂ D large ad child high

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
