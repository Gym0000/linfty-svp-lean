import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourRequest
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSweepMove
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveSizes

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideSweepFrame Preprocessing FasterSVP.GDD26
open SlideArena (moveFp sweepFp tables)
open private C5.SlideState C5.SlideState.mono C5.move_columns from LinftySVP.Layered.Proofs.C5.Cost
open private C5.moveAt_unit from LinftySVP.Layered.Proofs.C5.Slide
attribute [local irreducible] C5.moveAt C5.primalSweep C5.tour C5.slideLoop SlideSweep.remaining

private theorem sweepItem {s : SlideOracleV2.Interface (@exactMV)} (moves : MoveAccess s)
    (c : TourRequest) (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w)
    (U : Change c.d) (z : Ledger) (i len : ℕ) (inside : i+len≤c.d) (two : 2≤len)
    (state : C5.SlideState c.B U c.height) :
    let r := moveAt (@exactMV) c.B U i len false
    SlideArena.Prefix (z.calls++r.calls) c.hist →
    z.ops+r.localOps ≤ c.run.localOps → max z.peak r.peak ≤ c.run.peak →
    SweepMoveRun w (@exactMV) (SlideVisitV2.sweepMoveText s.code) c.B c.k
      (view c.layout c.B (SlideVisitV2.innerTop s c.layout)) U z i len := by
  intro r hit bill peak
  let v : MoveSite c := ⟨U,i,len,false,z.calls,inside,two,state,hit,(Nat.le_add_left ..).trans bill,
    (le_max_right ..).trans peak⟩
  obtain ⟨room,mw⟩ := c.page_geometry w fit
  have dn : c.d≤c.a.n := Nat.sub_le ..
  have kn := (block_range c.large).2.2
  change c.k≤c.d at kn
  obtain ⟨ow,pk⟩ := c.run_words w fit
  exact InstallWindow.ofPFrag (sweepMoveP w (@exactMV) s (c.providers s) c.layout c.B U z _ i len
    (c.innerBound s) (show len ≤ c.d by omega) hit room (by omega) (dn.trans_lt (by omega))
    (kn.trans_lt (dn.trans_lt (by omega))) (show i<w.hi by omega)
    ((Nat.size_le_size bill).trans ow) ((Nat.size_le_size peak).trans pk) (v.runP moves w fit))

private theorem tailVisits {s : SlideOracleV2.Interface (@exactMV)} (moves : MoveAccess s)
    (c : TourRequest) (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w)
    (n i b : ℕ) (U : Change c.d) (z : Ledger) (ix : c.d-c.k ≤ i) (cnt : i+n=max (c.d-c.k+1) c.k)
    (state : C5.SlideState c.B U b) (room : b+n*(2*c.d+1) ≤ c.height) :
    let r := SlideSweep.remaining (@exactMV) c.B i n U
    SlideArena.Prefix (z.calls++r.calls) c.hist →
    z.ops+r.localOps ≤ c.run.localOps → max z.peak r.peak ≤ c.run.peak →
    SweepTailWindows w (@exactMV) (SlideVisitV2.sweepMoveText s.code) c.B c.k
      (view c.layout c.B (SlideVisitV2.innerTop s c.layout)) n i U z := by
  induction n generalizing i b U z with
  | zero => intros; trivial
  | succ n ih =>
    intro rest hit bill peak
    let a := moveAt (@exactMV) c.B U i (c.d-i) false
    let t := SlideSweep.remaining (@exactMV) c.B (i+1) n a.out
    have eq : rest=a >>= fun V => SlideSweep.remaining (@exactMV) c.B (i+1) n V := SlideSweep.remaining_succ ..
    have h : SlideArena.Prefix ((z.calls++a.calls)++t.calls) c.hist := by
      simpa only [eq,SlideHistory.bind_calls,List.append_assoc,t] using hit
    rw [eq] at bill peak
    change z.ops+(a.localOps+t.localOps)≤_ at bill
    change max z.peak (max a.peak t.peak)≤_ at peak
    have hq := (block_range c.large).1
    have hk := (block_range c.large).2.1
    change 2≤c.d-c.k at hq
    change c.d-c.k≤c.k at hk
    have inside : i+(c.d-i) ≤ c.d := by omega
    have two : 2≤c.d-i := by omega
    refine ⟨sweepItem moves c w fit U z i _ inside two (C5.SlideState.mono state (by omega)) h.left
      (show z.ops+a.localOps ≤ c.run.localOps by omega) (show max z.peak a.peak ≤ c.run.peak by omega),?_⟩
    have st : C5.SlideState c.B a.out (b+(2*c.d+1)) :=
      ⟨C5.moveAt_unit _ c.B U state.1 inside false,C5.move_columns _ c.B (C5.Widths.projected_rank c.reach c.j) U state.1 state.2 i _
        inside (by omega) le_rfl (mv_exact _) false⟩
    apply ih (i+1) _ _ _ (by omega) (by omega) st (by (rw [Nat.succ_mul] at room; omega)) h
    · change z.ops+a.localOps+t.localOps≤_; omega
    · change max (max z.peak a.peak) t.peak≤_; omega

theorem visitedSweepP {s : SlideOracleV2.Interface (@exactMV)} (moves : MoveAccess s)
    (c : TourRequest) (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w)
    {f U ledger} (visit : TourOccurrence (@exactMV) c.B c.k c.fuel (f+1) U ledger) :
    let p := primalSweep (@exactMV) c.B c.k U
    let top := SlideVisitV2.innerTop s c.layout
    Top.PFrag w (SlideVisitV2.primalSweepText s.code) (SlideSweepFrame.area c.layout top)
      (SlideShort.WithHistory c.layout (SlideSweepFrame.inputs c.layout c.B U ledger.calls) ledger.calls)
      (SlideShort.WithHistory c.layout (exitWords c.layout ledger.calls p) (ledger.calls++p.calls))
      (sweepStepsV2 (@exactMV) c.B c.layout U ledger.calls) := by
  intro p top
  let q := c.d-c.k
  let n := max (c.k-1) q-q+1
  let z := initialLedger ledger.calls
  let a := moveAt (@exactMV) c.B U 0 q false
  let t := SlideSweep.remaining (@exactMV) c.B q n a.out
  obtain ⟨log,ops,pk⟩ := visit.head
  rw [c.log_eq] at log
  have sweep := (SlideTourFrame.itinerary _ c.B U ledger.calls log).left
  apply recoverPaid (runCountedV2 _ s (c.providers s) c.layout c.B U ledger.calls top (c.innerBound s) sweep)
  have eq := SlideSweep.model (@exactMV) c.B c.k U
  have h : SlideArena.Prefix ((z.calls++a.calls)++t.calls) c.hist := by
    simpa only [eq,SlideHistory.bind_calls,List.append_assoc,z,initialLedger,a,t,n,q] using sweep
  rw [SlideTourFrame.model] at ops pk
  have bill : a.localOps+t.localOps ≤ c.run.localOps := by
    have ep : p.localOps=a.localOps+t.localOps := congrArg Run.localOps eq
    change ledger.ops+(p.localOps+_+_) ≤ c.run.localOps at ops
    omega
  have peak : max a.peak t.peak ≤ c.run.peak := by
    have ep : p.peak=max a.peak t.peak := congrArg Run.peak eq
    change max ledger.peak (max (max p.peak _) _) ≤ c.run.peak at pk
    omega
  obtain ⟨hq,hk,kd⟩ := block_range c.large
  change 2≤c.d-c.k at hq
  change c.d-c.k≤c.k at hk
  change c.k≤c.d at kd
  have rank := C5.Widths.projected_rank c.reach c.j
  let b := 2*width c.B+(c.fuel-(f+1))*c.growth
  have st : C5.SlideState c.B U b := visit.height rank hq hk (mv_exact _)
  have left : c.fuel-(f+1)+1 ≤ c.fuel := by have := visit.remaining.1; omega
  have steps : n+1≤c.d+3 := by dsimp only [n,q]; omega
  have room : b+(2*c.d+1)+n*(2*c.d+1) ≤ c.height := by
    have x := Nat.mul_le_mul_right c.growth left
    have y := Nat.mul_le_mul_right (2*c.d+1) steps
    change 2*width c.B+(c.fuel-(f+1))*c.growth+(2*c.d+1)+n*(2*c.d+1) ≤ 2*width c.B+c.fuel*c.growth
    rw [Nat.succ_mul] at x y
    change _≤c.growth at y
    omega
  have first := sweepItem moves c w fit U z 0 q (by dsimp only [q]; omega) hq (C5.SlideState.mono st (by omega))
    h.left (show 0+a.localOps≤_ by omega) (show max 0 a.peak≤_ by omega)
  have next : C5.SlideState c.B a.out (b+(2*c.d+1)) := ⟨C5.moveAt_unit _ c.B U st.1 (show 0+q ≤ c.d by dsimp only [q]; omega) false,
    C5.move_columns _ c.B rank U st.1 st.2 0 q (show 0+q ≤ c.d by dsimp only [q]; omega) (Nat.zero_lt_of_lt hq) hk (mv_exact _) false⟩
  have rest := tailVisits moves c w fit n q _ a.out (z.afterRun a) le_rfl (by dsimp only [q,n]; omega)
    next room h (show (0+a.localOps)+t.localOps ≤ _ by omega) (show max (max 0 a.peak) t.peak ≤ _ by omega)
  obtain ⟨endAt,mw⟩ := c.page_geometry w fit
  have dn : c.d≤c.a.n := Nat.sub_le ..
  have topW : sweepFp c.layout+96<w.hi := by change sweepFp c.layout+96+96<w.hi at endAt; omega
  have hi : 257<sweepFp c.layout := by let l := c.layout; change 257<sweepFp l; tour_arena_bounds l
  obtain ⟨_,wide⟩ := moveInputWidths c.reach c.j c.large c.k U (C5.SlideState.mono st (by omega : b≤c.height))
  intro u hu
  obtain ⟨v,i,enter,_,_,atSweep⟩ := sweepOpenP w c.layout c.B U ledger.calls sweep.left top topW (dn.trans_lt (by omega)) (kd.trans_lt (dn.trans_lt (by omega)))
    (C5.Widths.change_plane_of_width U ((C5.Widths.std wide (by decide)).trans (std_in_page fit))) u hu
  obtain ⟨out,j,run,_⟩ := sweepControllerP w (@exactMV) _ c.B c.k _ U z (by omega) (by omega) kd
    first rest v atSweep
  exact ⟨out,i+(j+0),SlideLink.steps openTexts _ (enter.seq (run.seq (Steps.skip w out)))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
