import LinftySVP.Layered.Impl.ReduceBasis.SlideTourTransactionV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideTourVisitV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideCountedSweepV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLoopTransactionV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortPortV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideRemainingFunding

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)

/-- Include every selected V2 query advance once in the real sweep or the
final dual move of this tour. A different trace prefix never enters the loop. -/
noncomputable def tourCharge {m d k total} (o : Oracle) (B : Mat m d) (l : Layout m d k total)
    (_ : ℕ) (U : Change d) (s : Ledger) : ℕ := by
  classical
  exact if h : SlideArena.Prefix (s.calls++(C5.tour o B k U).calls) total then
    664 + SlideSweepFrame.sweepStepsV2 o B l U s.calls + SlideTourFrame.numericFeeV2 o B U l s.calls h
  else 0

theorem measured {m d k total} (o : Oracle) (provider : SlideOracleV2.Interface o) {hi : ℕ → ℕ}
    (visits : ∀ q∈total, Visit provider hi q.basis) (B : Mat m d) (l : Layout m d k total)
    (fuel top : ℕ) (cap : Bound l hi top) (n : ℕ) (U : Change d) (s : Ledger)
    (hit : SlideArena.Prefix (s.calls++(C5.slideLoop o B k n U).calls) total) :
    SlideFuel.Measured o B k (SlideInner.view l B fuel top) (oneTourText provider.code)
      (tourCharge o B l) n U s := by
  induction n generalizing U s with
  | zero => trivial
  | succ n ih =>
    let r := C5.tour o B k U
    let next (p : Bool × Change d) : Run (Change d) := if p.1 then C5.slideLoop o B k n p.2 else pure p.2
    have eq : C5.slideLoop o B k (n+1) U = r >>= next := rfl
    have pos : SlideArena.Prefix ((s.calls++r.calls)++(next r.out).calls) total := by
      simpa only [eq,SlideHistory.bind_calls,List.append_assoc] using hit
    constructor
    · let h := pos.left
      let c := SlideSweepFrame.sweepStepsV2 o B l U s.calls
      let x := SlideTourFrame.numericFeeV2 o B U l s.calls h
      have sweep := SlideSweepFrame.runCountedV2 o provider visits l B U s.calls top cap
        (SlideTourFrame.itinerary o B U s.calls h).left
      have tour := SlideTourFrame.fromSweepV2 o provider visits l B U s.calls top c cap h sweep
      have whole := SlideOneTour.oneV2 o provider.code l B fuel (n+1) U (SlideFuel.withCredit s)
        top (508+c+x) cap.frames h tour
      apply whole.widen (fun _ a => a) (fun _ a => a)
      rw [tourCharge,dite_eq_left (show SlideArena.Prefix (s.calls++(C5.tour o B k U).calls) total from h)]
      change 156+(508+c+x) ≤ 664+c+x
      omega
    · intro on
      have e : next r.out=C5.slideLoop o B k n r.out.2 := by simp [next,on,r]
      apply ih r.out.2 (s.afterRun r)
      rw [←e]; exact pos

noncomputable def innerCharge {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h) :=
  let n := SlideInner.bitsOfVolume B k+1
  SlideInner.prefixFee l B+(91+
    (SlideFuel.total o B k (tourCharge o B l) n 1 SlideInner.emptyLedger+SlideLoopFrame.reserve d n)+63)

noncomputable def innerTop {m d k h} {o : Oracle} (s : SlideOracleV2.Interface o) (l : Layout m d k h) :=
  SlideInner.ceiling l (frameCeiling l (ceiling s h))

theorem inner {m d k} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d)
    (l : Layout m d k (C5.slide o B k).calls) (ad : SlideOracleV2.Admissible B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) :
    SlideSelectedV2.Inner o s B l (innerTop s l) (innerCharge o B l) := by
  let n := SlideInner.bitsOfVolume B k+1
  let top := innerTop s l
  let h := (C5.slide o B k).calls
  let limit := ceiling s h
  have cap : Bound l limit top := (bounded l limit).mono ((le_max_right ..).trans (le_max_right ..))
  let cost := tourCharge o B l
  let r := C5.slideLoop o B k n 1
  have calls : r.calls=h := by dsimp only [h]; rw [SlideInner.slideModel]
  have hit : SlideArena.Prefix (SlideInner.emptyLedger.calls++r.calls) h := ⟨[],(List.append_nil _).trans calls⟩
  have tours := measured o s (visit s B ad hq hk ex) B l n top cap n 1 SlideInner.emptyLedger hit
  have room : r.calls.length ≤ h.length ∧ SlidePort.wordsUsed r.calls ≤ SlidePort.wordsUsed h := by
    rw [calls]; exact ⟨le_rfl,le_rfl⟩
  let fee := SlideFuel.total o B k cost n 1 SlideInner.emptyLedger+SlideLoopFrame.reserve d n
  have loop := SlideInner.countedLoopV2 o s.code l B n top 1 room cost tours
  have thick : SlideInner.loopWork l ≤ top := le_max_left ..
  have numeric : Gram.limit (l.work+96) m d ≤ top := (le_max_left ..).trans (le_max_right ..)
  have child := SlideInner.wrapCountedV2 o (slideLoopText s.code) B l top fee thick loop
  let E := SlideShort.childArea l top
  have start := SlideInstall.keepPaid (SlideInner.prefixPaid l B) (E := E) (by
    intro j hj; dsimp only [E,SlideShort.childArea]
    simp only [SlideInner.prefixArea,SlideNested.startArea,SlideGram.volumeArea,SlideGram.identityArea,feeWrites,meterWrites,
      SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hj ⊢
    dsimp only [SlideInner.loopWork,SlideInner.loopFp] at thick; short_layout l) (fun _ a => a) (fun _ _ _ _ a => a)
  have go := SlideLink.paid SlideInner.texts _ start (child.seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl))
  exact go.widen (fun _ a => a) (fun _ a => a) (by
    change SlideInner.prefixFee l B+(91+fee+63+0) ≤ SlideInner.prefixFee l B+(91+fee+63); omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
