import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueStart
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueFlatten
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueInputs
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueSave
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueFinish

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5

/-- Caller-window execution of the first dense LLL, before the descending visits. -/
abbrev ReserveInitialLLL : Prop :=
  ∀ {m d} (p : ℕ) (B : Mat m d), 257<p → SlideOracleV2.Admissible B →
    ∀ w, (reserveStar.budget p B).fits w → InitialLLLIn w B (firstScratch (p+2*m*d) d)

/-- All non-iteration stages of the exact provider, given only the initial numerical kernel path. -/
theorem concreteGlue_of_parts (R : UniformPreparedResources) (tail : UniformPreparedSpec.Endpoint R)
    (law : ReservePreparedWordLaw R) (initial : ReserveInitialLLL) :
    ∀ {m d} (p : ℕ) (B : Mat m d), 257<p → SlideOracleV2.Admissible B →
      ∀ w, (reserveStar.budget p B).fits w → WindowStages R p B (reserveTop p B) w := by
  intro m d p B hp ad w fit
  obtain ⟨regs,guard⟩ := glueRegistersGuard p B hp ad fit
  exact ⟨regs,guard,glueStart_of_initialLLL p B hp ad fit (initial p B hp ad w fit),
    glueFlatten p B hp ad fit,glueInputs p B hp ad fit,glueSave p B hp ad fit,
    (reserve_tail_prepared tail p B ad hp (reserve_prepared_words law B ad).1).2.fits fit,
    glueFinish R tail p B hp ad fit⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
