import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedTransaction
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortLocalRule
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSuffixSourceAccess

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort

theorem calledFixed_of_inner (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d) (large : 4 ≤ d)
    (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257 < child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let s := SlideOracleV2.basicProvider basic
    sourceFixed (SlideSelectedV2.slideText s.code) (Known (childInputs l D)) →
    sourceFixed (SlideSelectedV2.called s) (Known (openingOut l D)) := by
  intro l s valid
  let r := slide (@basicMV) D (half d)
  let top := SlideVisitV2.innerTop s l
  let fee := SlideVisitV2.innerCharge (@basicMV) D l
  obtain ⟨lo,hk,_⟩ := SlideOracleV2.half_range large
  have sep : l.fp+96 ≤ l.work := by short_layout l
  have head := FixedPaid.fromPlaced (SlideShort.enter l D) (by
    intro u v w j pre st
    have pair : Known [reg 3 l.fp,field l.fp 11 l.work] u := by
      apply Journal.read (j := Journal.entry (openingOut l D)) (fun _ h => known_of_mem pre h)
      slide_read_sources
    exact Call.enterFixed l.high sep ((scalar_holds ..).mp pair.1) ((scalar_holds ..).mp pair.2.1) st)
  have inner := FixedPaid.mk (SlideVisitV2.inner (@basicMV) s D l ad lo hk (basic_exact _)) valid
  have tail := FixedPaid.fromPlaced (SlideInvoke.resume false l.fp l.work 0 0 l.high sep low (report r l))
    (fun hu st => Call.restoreFixed false l.high (by short_layout l) ((scalar_holds ..).mp hu.1)
      ((scalar_holds ..).mp hu.2.1) st)
  suffices joined : FixedPaid (SlideSelectedV2.called s) (parentArea l.fp (max top (l.work+96))) (Known (openingOut l D))
      (WithHistory l (live l low D r) r.calls) (79+fee+63) from joined.fixed
  replay_short_instance (SlideSelectedV2.innerCall (@basicMV) s D l top fee
    (SlideVisitV2.inner (@basicMV) s D l ad lo hk (basic_exact _)))
    replacing [Paid => @FixedPaid,SlideMemory.PaidRule => (fun t A xs ys c => FixedPaid t A (Known xs) (Known ys) c),
      SlideInstall.keepPaid => @Invoke.keepPaid,Paid.seq => @Tours.seq,
      Paid.widen => @Tours.widen,SlideLink.paid => (fun D P Q S a b xs t f g => @FixedPaid.before xs t D P Q S a b f g)]
    calls [SlideShort.enter => head,SlideVisitV2.inner => inner,SlideInvoke.resume => tail]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
