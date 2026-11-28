import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReserve
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunParts

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort
open ConditionBank (code virtual)
open ArrayAudit (facts)

/-- The written interval is the original physical arena. The additional top
allows the numeric LLL counter; the two subprograms only need to run for
windows fitting the repaired budget. -/
def ShortFuelPhases (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d)
    (child : ℕ) (high : 257<child) : Prop :=
  let s := SlideOracleV2.basicProvider basic
  let l := canonical (@basicMV) (Mapped.shortArgs D) child high
  let r := slide (@basicMV) D (half d)
  let E := Face.bankArea ∪ Finset.Ico child (shortBudget child D).top
  ∀ w, (shortBudget₂ child D).fits w →
    ShortBank.Phase w E (SlideSelectedV2.called s) (Known (openingOut l D)) ∧
    ShortBank.Phase w E (basicSuffix Mapped.basicCode) (WithHistory l (live l low D r) r.calls)

theorem short_saved_of_fuel_phases (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d)
    (child : ℕ) (high : 257<child) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (parts : ShortFuelPhases basic D child high) (w : Window) (fit : (shortBudget₂ child D).fits w) :
    Top.PFrag w (code (ChildText.short Mapped.basicCode)) (Face.bankArea ∪ Finset.Ico child (shortBudget child D).top)
      (fun u => Represents (facts (SlidePort.seed child (Mapped.shortArgs D) .shortVia)) (virtual u))
      (shortSaved D child) (shortVia (@basicMV) D (half d)).work := by
  let a := Mapped.shortArgs D
  let s := SlideOracleV2.basicProvider basic
  let l := canonical (@basicMV) a child high
  let t := ChildText.short Mapped.basicCode
  obtain ⟨lo,hi,_⟩ := SlideOracleV2.half_range large
  have orig := uniformPaid (SlideShort.opening (@basicMV) a child high)
  have body := uniformPaid (SlideSelectedV2.innerCall (@basicMV) s D l
    (SlideVisitV2.innerTop s l) (SlideVisitV2.innerCharge (@basicMV) D l)
    (SlideVisitV2.inner (@basicMV) s D l ad lo hi (basic_exact _)))
  have trace : ∀ v, (shortBudget₂ child D).fits v → ∀ u, Represents (facts (SlidePort.seed child a .shortVia)) (virtual u) →
      ∃ z j, Steps v (code t) u z j ∧ SameOutside (Face.bankArea ∪ Finset.Ico child (shortBudget child D).top) u z ∧
        ∃ orig x, Steps orig t (virtual u) x j ∧ ConditionBank.Aligned x z := by
    intro win fits u seed
    obtain ⟨called,suffix⟩ := parts win fits
    have opening := short_opening_in D child high ad win ((shortBudget₂_covers child D).fits fits)
    obtain ⟨x,y,j,src,ren,fr,al⟩ := (opening.seq orig (called.seq body suffix)) _ u seed (ConditionBank.virtual_aligned u)
    let rest : Text := .seq (SlideSelectedV2.called s) (basicSuffix Mapped.basicCode)
    exact ⟨y,j,SlideLink.steps (openingTexts.map code) (code rest) ren,fr,win,x,SlideLink.steps openingTexts rest src,al⟩
  apply ShortPage.recoverPaid (short_of_local basic D child _ high large ad ⟨shortBudget₂ child D,trace⟩)
  intro u hu
  obtain ⟨v,k,path,_,_⟩ := trace w fit u hu
  exact ⟨v,k,path⟩

/-- Direct use at the reserved conditioner visit, with the old physical write
set and its durable directory, exact returned coefficients and paid ledger. -/
theorem short_saved_at_reserve_of_fuel_phases {R} (rb : UniformPreparedSpec.Endpoint R)
    {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) (p : ℕ) (hp : 257<p)
    {j : ℕ} (hj : j<d) (large : 4≤d-j) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let D := visitDual B j
    let child := visitWork p B j+7
    let high : 257<child := by have := visit_work_high p B hp hj.le; dsimp only [child]; omega
    ShortFuelPhases (basic_of_endpoint rb) D child high →
    Top.PFrag w (code (ChildText.short Mapped.basicCode)) (Face.bankArea ∪ Finset.Ico child (shortBudget child D).top)
      (fun u => Represents (facts (SlidePort.seed child (Mapped.shortArgs D) .shortVia)) (virtual u))
      (shortSaved D child) (shortVia (@basicMV) D (half (d-j))).work := by
  intro D child high phases
  exact short_saved_of_fuel_phases (basic_of_endpoint rb) D child high large (visit_admissible B ad hj) phases w
    ((reserve_short_budget₂ p B ad hp hj).fits fit)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
