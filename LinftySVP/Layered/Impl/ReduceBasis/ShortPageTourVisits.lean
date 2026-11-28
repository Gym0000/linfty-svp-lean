import LinftySVP.Layered.Impl.ReduceBasis.ShortPageOneTour
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourExecution

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideInner
open FasterSVP.GDD26 Preprocessing
open private C5.SlideState C5.input_columns from LinftySVP.Layered.Proofs.C5.Cost
open private C5.ArithmeticProof.initial_basis from LinftySVP.Layered.Proofs.C5.Arithmetic
open private ShortPage.loop_words from LinftySVP.Layered.Impl.ReduceBasis.ShortPageTrajectory

/-- The actual cursor, including its history even if the current dual proposal is discarded. -/
inductive TourOccurrence {m d} (o : Oracle) (B : Mat m d) (k fuel : ℕ) :
    ℕ → Change d → Ledger → Prop where
  | first : TourOccurrence o B k fuel fuel 1 emptyLedger
  | next {n U s} : TourOccurrence o B k fuel (n+1) U s → (tour o B k U).out.1=true →
      TourOccurrence o B k fuel n (tour o B k U).out.2 (s.afterRun (tour o B k U))

theorem TourOccurrence.remaining {m d o k fuel n U s} {B : Mat m d} (v : TourOccurrence o B k fuel n U s) :
    n ≤ fuel ∧ s.afterRun (slideLoop o B k n U) = emptyLedger.afterRun (slideLoop o B k fuel 1) := by
  induction v with
  | first => exact ⟨le_rfl,rfl⟩
  | @next n U s _ yes ih =>
    refine ⟨by omega,?_⟩
    rw [←ih.2,slideLoop,Ledger.bind_eq]
    simp only [yes,ite_true]

theorem TourOccurrence.height {m d o k fuel n U s} {B : Mat m d} (v : TourOccurrence o B k fuel n U s)
    (rank : FullColRank B) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) :
    C5.SlideState B U (2*width B+(fuel-n)*((d+3)*(2*d+1))) := by
  induction v with
  | first =>
    simp only [Nat.sub_self,zero_mul,Nat.add_zero]
    exact ⟨by simp,by rw [C5.ArithmeticProof.initial_basis]; exact C5.input_columns B _ le_rfl⟩
  | @next n U s v _ ih =>
    have le := v.remaining.1
    have e : fuel-n=(fuel-(n+1))+1 := by omega
    rw [e,Nat.add_mul,one_mul,←Nat.add_assoc]
    exact tour_state o B rank hq hk ex U ih

theorem TourOccurrence.head {m d o k fuel n U s} {B : Mat m d} (v : TourOccurrence o B k fuel (n+1) U s) :
    let r := tour o B k U
    let all := slideLoop o B k fuel 1
    SlideArena.Prefix (s.calls++r.calls) all.calls ∧
      s.ops+r.localOps ≤ all.localOps ∧ max s.peak r.peak ≤ all.peak := by
  intro r all
  let tail (b : Bool × Change d) : Run (Change d) := if b.1 then slideLoop o B k n b.2 else pure b.2
  have same := v.remaining.2
  rw [slideLoop] at same
  change s.afterRun (r >>= tail)=emptyLedger.afterRun all at same
  rw [Ledger.bind_eq] at same
  refine ⟨⟨(tail r.out).calls,congrArg Ledger.calls same⟩,?_,?_⟩
  · have eq := congrArg Ledger.ops same
    change s.ops+r.localOps+(tail r.out).localOps=0+all.localOps at eq
    omega
  · simpa only [Ledger.afterRun,emptyLedger,Nat.zero_max] using
      (le_max_left _ _).trans (congrArg Ledger.peak same).le

/-- Safety of the tour body at its own initialized frame on each reached occurrence. -/
def VisitedTourBodies (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A → ∀ j : Fin a.n,
    64 ≤ a.n-j.val → ∀ (fp : ℕ) (high : 257<fp),
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let f := bitsOfVolume B k+1
    ∀ {n U z}, TourOccurrence (@exactMV) B k f (n+1) U z →
      Placements.RunsInPage a fp (SlideVisitV2.tourText s.code)
        (SlideShort.WithHistory l (SlideTourFrame.inputs l B U z.calls) z.calls)

theorem tourResources_of_visited {s : SlideOracleV2.Interface (@exactMV)} (body : VisitedTourBodies s) :
    TourResources s := by
  intro a A reach j large fp high B k l f _ w fit
  let o : Oracle := @exactMV
  let top := SlideVisitV2.innerTop s l
  let full := slideLoop o B k f 1
  let hist := (slide o B k).calls
  let h := SlideVisitV2.ceiling s hist
  have logs : full.calls=hist := by dsimp only [hist]; rw [slideModel]
  have cap : SlideVisitV2.Bound l h top := (SlideVisitV2.bounded l h).mono ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨hq,hk,kd⟩ := block_range large
  have providers := SlideVisitV2.visit s B (SlideOracleV2.round_suffix A reach.1.1 j) hq hk (mv_exact _)
  have lim := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at lim
  have pad := Nat.pow_le_pow_left (show 2 ≤ a.n+2 by omega) 2
  have hm : a.n<w.hi := by nlinarith
  have kh : k≤a.n := kd.trans (Nat.sub_le ..)
  have fuel := fuel_in_page reach j k
  have cap' : fp+page a.n a.S ≤ w.hi := fit.1
  change f ≤ page a.n a.S at fuel
  obtain ⟨sum,report⟩ := ShortPage.loop_words reach j large fp high w fit
  have wholePeak : full.peak.size ≤ (w.env 0).width :=
    (Nat.size_le_size (le_max_right (width B+bitsOfVolume B k) full.peak)).trans report.peak
  have each (n : ℕ) (U : Change (a.n-j.val)) (z : Ledger) (v : TourOccurrence o B k f n U z) :
      TourWindows w o B k (view l B f top) (SlideVisitV2.oneTourText s.code) n U z := by
    induction n generalizing U z with
    | zero => trivial
    | succ n ih =>
      let r := tour o B k U
      obtain ⟨log,ops,pk⟩ := v.head
      have hit : SlideArena.Prefix (z.calls++r.calls) hist := logs ▸ log
      have sweep := SlideSweepFrame.runCountedV2 o s providers l B U z.calls top cap
        (SlideTourFrame.itinerary o B U z.calls hit).left
      have run := recoverPaid (SlideTourFrame.fromSweepV2 o s providers l B U z.calls top _ cap hit sweep) (body a A reach j large fp high v w fit)
      constructor
      · apply oneTourP w o s.code l B f (n+1) U (SlideFuel.withCredit z) top _ cap.frames (by (simp only [loopWork,loopFp]; omega)) hm
          (Nat.lt_of_le_of_lt (Nat.sub_le ..) hm) (kh.trans_lt hm) (Top.abBelow (lt_of_le_of_lt v.remaining.1 (by omega))) _ _ hit run
        · change (z.ops+1+r.localOps).size ≤ _
          exact (Nat.size_le_size (by change z.ops+r.localOps ≤ full.localOps at ops; omega :
            z.ops+1+r.localOps ≤ full.localOps+1)).trans sum
        · exact (Nat.size_le_size pk).trans wholePeak
      · intro yes; exact ih _ _ (v.next yes)
  exact each f 1 emptyLedger .first

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
