import LinftySVP.Layered.Impl.ReduceBasis.SlideCandidateFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideOuterFundingV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open SlideShort (Layout)
open private C5.moveAt_unit C5.primalSweep_unit from LinftySVP.Layered.Proofs.C5.Slide

private theorem sweepMoveCharge {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h)
    (U : Change d) (s : Ledger) (i n debit : ℕ) (ad : SlideOracleV2.Admissible B)
    (unit : IsUnit U.det) (pos : 0<n) (inside : i+n ≤ d) (reserve : debit ≤ 13+SlideSweep.frameReserve d) :
    SlideSweepFrame.ChargeV2 o B l U s i n debit := by
  intro hit
  let a := SlideArena.moveLayout l s.calls n false (SlideArena.moveRoom o B U l s.calls i n false hit)
  have amount := moveFunded o B U a i false ad unit pos inside
  change 166+movePrice o a B U i false+debit ≤ (C5.moveAt o B U i n false).work
  change movePrice o a B U i false+(166+13+SlideSweep.frameReserve d)+_+_ ≤ _ at amount
  omega

theorem sweepCharges {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h)
    (U : Change d) (old : Ledger) (ad : SlideOracleV2.Admissible B) (unit : IsUnit U.det)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) : SlideSweepFrame.ChargesV2 o B l U old (SlideSweep.frameReserve d) := by
  have tail (n i : ℕ) (V : Change d) (s : Ledger) (vu : IsUnit V.det) (room : i+n ≤ d) :
      SlideSweepFrame.TailChargesV2 o B l n i V s := by
    induction n generalizing i V s with
    | zero => trivial
    | succ n ih =>
      have inside : i+(d-i) ≤ d := by omega
      have head := sweepMoveCharge o B l V s i (d-i) 12 ad vu (by omega) inside (by omega)
      exact ⟨head,ih (i+1) _ _ (C5.moveAt_unit o B V vu inside false) (by omega)⟩
  let q := d-k
  let r := C5.moveAt o B U 0 q false
  have first : 0+q ≤ d := by dsimp [q]; omega
  refine ⟨sweepMoveCharge o B l U old 0 q _ ad unit (by dsimp [q]; omega) first le_rfl,?_⟩
  exact tail _ q r.out (old.afterRun r) (C5.moveAt_unit o B U unit first false) (by dsimp [q]; omega)

theorem eachTour {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h) (U : Change d) (past : List Query)
    (ad : SlideOracleV2.Admissible B) (unit : IsUnit U.det) (hq : 2 ≤ d-k) (hk : d-k ≤ k) : TourCharges o B U l past := by
  refine ⟨sweepCharges o B l U _ ad unit hq hk,?_⟩
  intro hit
  let p := C5.primalSweep o B k U
  let n := d-k
  let q := C5.moveAt o B p.out 1 n true
  let X := C5.applyChange B p.out
  let A := C5.block X 1 n
  let v := SlideMove.subRun o A true
  let Z := combine p.out (embed 1 v.out)
  let a := SlideMove.widthArg B X A p.out
  let b := SlideTidy.costArg B Z
  let l' := SlideArena.moveLayout l (past++p.calls) n true (SlideTourFrame.room o B U l past hit)
  have inside : 1+n ≤ d := by dsimp only [n]; omega
  have pu : IsUnit p.out.det := C5.primalSweep_unit o B k (by omega) U unit
  have qu : IsUnit q.out.det := C5.moveAt_unit o B p.out pu inside true
  have move := moveFunded o B p.out l' 1 true ad pu (by dsimp only [n]; omega) inside
  change movePrice o l' B p.out 1 true+callerReserve d+8*(a+2)^8+8*(b+2)^8 ≤ q.work at move
  have pWidth : width B+width (intMatrixRat p.out) ≤ a := by dsimp only [a,SlideMove.widthArg]; omega
  have outEq : q.out=LLL.updated (C5.applyChange B Z) Z := by
    change (C5.moveAt o B p.out 1 n true).out=_
    rw [SlideMove.model]; change (C5.tidy B Z).out=_
    rw [SlideTidy.model]; rfl
  have qWidth : width (intMatrixRat q.out) ≤ b := by
    rw [outEq]; dsimp only [b,SlideTidy.costArg]; omega
  have cand := SlideTour.candidateFunded B p.out q.out (SlideArena.tables l) ad pu qu a b pWidth qWidth
  let fee := arithmeticFee (width X+width (C5.applyChange B q.out))
  let cost := SlideTour.candidateFee (SlideArena.tables l) B p.out q.out
  change 664+cost ≤ 8*(a+2)^8+8*(b+2)^8+fee at cand
  change 664+(movePrice o l' B p.out 1 true+cost) ≤ q.work+fee
  omega

theorem trajectoryCharges {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h)
    (ad : SlideOracleV2.Admissible B) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k)
    (fuel : ℕ) (U : Change d) (s : Ledger) (unit : IsUnit U.det) : Charges o B l fuel U s := by
  induction fuel generalizing U s with
  | zero => trivial
  | succ n ih =>
    exact ⟨eachTour o B l U s.calls ad unit hq hk,fun _ => ih _ _ (C5.tour_unit o B ad.independent k hq hk ex U unit)⟩

/-- The canonical shortVia owes no advance at return. The same Steps witness
carries the frozen work bound, relocated coefficients, whole log and both parked cursors. -/
theorem returns {o : Oracle} (s : SlideOracleV2.Interface o) : SlideOracleV2.ShortReturns s := by
  intro m d fp B k ad hq hk ex hp
  exact within_of_charges o s B k fp ad hq hk ex hp
    (trajectoryCharges o B _ ad hq hk ex _ 1 _ (by simp))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
