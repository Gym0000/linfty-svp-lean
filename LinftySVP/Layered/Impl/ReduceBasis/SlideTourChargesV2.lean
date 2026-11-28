import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveChargesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortReturnsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)

def TourCharges {m d k total} (o : Oracle) (B : Mat m d) (U : Change d)
    (l : Layout m d k total) (past : List Query) :=
  let p := C5.primalSweep o B k U
  let q := C5.moveAt o B p.out 1 (d-k) true
  let w := width (C5.applyChange B p.out)+width (C5.applyChange B q.out)
  SlideSweepFrame.ChargesV2 o B l U (SlideSweepFrame.initialLedger past) (SlideSweep.frameReserve d) ∧
    ∀ visit : SlideArena.Prefix (past++(C5.tour o B k U).calls) total,
      664+SlideTourFrame.numericFeeV2 o B U l past visit ≤ q.work+arithmeticFee w

def Charges {m d k total} (o : Oracle) (B : Mat m d) (l : Layout m d k total) :
    ℕ → Change d → Ledger → Prop
  | 0,_,_ => True
  | n+1,U,s => let r := C5.tour o B k U
    TourCharges o B U l s.calls ∧ (r.out.1=true → Charges o B l n r.out.2 (s.afterRun r))

private theorem tourSum {a b p q f : ℕ} (x : a≤p) (y : 664+b≤q+f) : 664+a+b≤p+q+f := by omega

theorem incurred {m d k total} (o : Oracle) (B : Mat m d) (l : Layout m d k total) (n : ℕ)
    (U : Change d) (s : Ledger) (pay : Charges o B l n U s)
    (hit : SlideArena.Prefix (s.calls++(C5.slideLoop o B k n U).calls) total) :
    SlideFuel.total o B k (tourCharge o B l) n U s ≤ (C5.slideLoop o B k n U).work := by
  induction n generalizing U s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let r := C5.tour o B k U
    let rest (p : Bool × Change d) : Run (Change d) := if p.1 then C5.slideLoop o B k n p.2 else pure p.2
    have eq : C5.slideLoop o B k (n+1) U=r >>= rest := rfl
    have pos : SlideArena.Prefix ((s.calls++r.calls)++(rest r.out).calls) total := by
      simpa only [eq,SlideHistory.bind_calls,List.append_assoc] using hit
    have sweep := SlideSweepFrame.sweep_le o B l U s.calls pay.1.1 (SlideTourFrame.itinerary o B U s.calls pos.left).left
    have head : tourCharge o B l (n+1) U s ≤ r.work := by
      rw [tourCharge,dite_eq_left pos.left]
      change _ ≤ (C5.tour o B k U).work
      rw [SlideTrajectory.tourBill]
      exact tourSum sweep (pay.1.2 pos.left)
    rw [eq,work_bind,SlideFuel.total]
    apply Nat.add_le_add head
    cases improved : r.out.1 with
    | false =>
      exact Nat.zero_le _
    | true =>
      have follows : rest r.out=C5.slideLoop o B k n r.out.2 := by simp [rest,improved]
      simp only [if_pos rfl, follows]
      apply ih _ _ (pay.2 improved)
      rw [←follows]; exact pos

/-- Canonical shortVia at the frozen price from two purely numerical obligations.
Every physical child, its provider credit, the paid outer frame and the return are constructed here. -/
theorem funded {m d} (o : Oracle) (provider : SlideOracleV2.Interface o) (B : Mat m d) (k fp : ℕ)
    (ad : SlideOracleV2.Admissible B) (hq : 2≤d-k) (hk : d-k≤k) (ex : ExactUpTo o k) (hp : 257<fp)
    (funds : let l := SlideShort.canonical o (SlideOracleV2.shortArgs B k) fp hp
      Charges o B l (SlideInner.bitsOfVolume B k+1) 1 SlideInner.emptyLedger)
    (outer : let l := SlideShort.canonical o (SlideOracleV2.shortArgs B k) fp hp
      SlideBudget.actual (SlideInner.volumePath l B)+SlideBudget.actual (SlideShort.projectionPath l (SlideShort.transformed o B k)) ≤
        availableAfterProduct o B l) :
    SlideOracleV2.ShortWithin provider fp B k := by
  apply within_of_steps o provider B k fp ad hq hk ex hp
  apply settle o (SlideOracleV2.shortArgs B k) fp hp _ outer
  apply incurred _ _ _ _ _ _ funds
  rw [SlideInner.slideModel]
  exact ⟨[],List.append_nil _⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
