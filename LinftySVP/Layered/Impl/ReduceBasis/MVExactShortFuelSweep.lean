import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortCandidateVisit
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReserve
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSweepMove

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner ShortPage
open private visitPrefix from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunVisits
open private stateWidths from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortCandidateVisit
open private loopWords from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunTours
open private C5.SlideState.mono from LinftySVP.Layered.Proofs.C5.Cost
attribute [local irreducible] C5.primalSweep C5.moveAt C5.slide C5.slideLoop C5.tour

def ShortMoveBody {m d k hist} (w : Window) (D : Mat m d) (l : SlideShort.Layout m d k hist)
    (U : Change d) (past : List Query) (i len : ℕ) (dual : Bool) : Prop :=
  ∀ rm : SlideArena.OneRoom l past len, InstallWindow.Safety w (SlideVisitV2.moveAtText Mapped.basicCode)
    (SlideMove.entry (SlideArena.moveLayout l past len dual rm) D U i dual)

/-- At half rank the sweep has exactly two moves, including for odd dimension. -/
theorem shortHalfSweep {m d} (o : Oracle) (D : Mat m d) (U : Change d) :
    let k := half d
    let q := d-k
    primalSweep o D k U=(moveAt o D U 0 q false >>= fun A => moveAt o D A q (d-q) false) := by
  intro k q
  rw [SlideSweep.model,max_eq_right (by (dsimp [q,k,half]; omega)),Nat.sub_self]
  simp only [SlideSweep.remaining,List.range'_succ,List.range'_zero,List.foldlM_cons,List.foldlM_nil]
  simp [Bind.bind,Pure.pure,paid,q]

def ShortTourMoves {m d} (D : Mat m d) (child : ℕ) (high : 257<child) (w : Window) : Prop :=
  let o : Oracle := @basicMV
  let k := half d
  let q := d-k
  let l := canonical o (Mapped.shortArgs D) child high
  ∀ n U z, TourOccurrence o D k (bitsOfVolume D k+1) (n+1) U z →
    let a := moveAt o D U 0 q false
    let s := primalSweep o D k U
    ShortMoveBody w D l U z.calls 0 q false ∧
    ShortMoveBody w D l a.out (z.calls++a.calls) q (d-q) false ∧
    ShortMoveBody w D l s.out (z.calls++s.calls) 1 q true

private theorem sweepFromTwo (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d) (large : 4 ≤ d)
    (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child) (w : Window)
    (fit : (shortBudget₂ child D).fits w) {n U z} (occ : TourOccurrence (@basicMV) D (half d)
      (bitsOfVolume D (half d)+1) (n+1) U z) :
    let o : Oracle := @basicMV
    let k := half d
    let q := d-k
    let l := canonical o (Mapped.shortArgs D) child high
    let a := moveAt o D U 0 q false
    ShortMoveBody w D l U z.calls 0 q false →
    ShortMoveBody w D l a.out (z.calls++a.calls) q (d-q) false →
    InstallWindow.Safety w (SlideVisitV2.primalSweepText Mapped.basicCode)
      (WithHistory l (SlideSweepFrame.inputs l D U z.calls) z.calls) := by
  intro o k q l a left right
  let b := moveAt o D a.out q (d-q) false
  let s := SlideOracleV2.basicProvider basic
  let p := primalSweep o D k U
  let f := bitsOfVolume D k+1
  let whole := slideLoop o D k f 1
  let top := SlideVisitV2.innerTop s l
  let v := SlideSweepFrame.view l D top
  let e := SlideSweepFrame.initialLedger z.calls
  let hist := (slide o D k).calls
  let ceiling := SlideVisitV2.ceiling s hist
  have bd : SlideVisitV2.Bound l ceiling top := (SlideVisitV2.bounded l ceiling).mono ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨hq,hk,kd⟩ := SlideOracleV2.half_range large
  have provider := SlideVisitV2.visit s D ad hq hk (basic_exact _)
  have visit := (SlideTourFrame.itinerary o D U z.calls (visitPrefix occ)).left
  have eq : p=(_ >>= _) := shortHalfSweep o D U
  have logs : p.calls=a.calls++b.calls := congrArg Run.calls eq
  have total : p.localOps=a.localOps+b.localOps := congrArg Run.localOps eq
  have peaks : p.peak=max a.peak b.peak := congrArg Run.peak eq
  have both : SlideArena.Prefix ((z.calls++a.calls)++b.calls) hist := by
    rw [List.append_assoc,←logs]; exact visit
  obtain ⟨_,ops,pk⟩ := occ.head
  rw [SlideTourFrame.model] at ops pk
  change z.ops+(p.localOps+_+_) ≤ whole.localOps at ops
  change max z.peak (max (max p.peak _) _) ≤ whole.peak at pk
  have old := (shortBudget₂_covers child D).fits fit
  obtain ⟨bb,rep⟩ := loopWords D large ad child high w old
  have pw : whole.peak.size ≤ (w.env 0).width :=
    (Nat.size_le_size (le_max_right (width D+bitsOfVolume D k) whole.peak)).trans rep.peak
  obtain ⟨pad,mw,dw,_,wid⟩ := short_window_room D child high ad w old
  have endAt : SlideArena.moveFp l+96<w.hi := by
    simp only [SlideArena.moveFp,SlideArena.sweepFp,SlideArena.tables,SlideTour.Tables.work,SlideTour.Tables.right,
      SlideTour.Tables.left,SlideTour.Tables.y,SlideTour.Tables.x,SlideTour.Tables.q,loopWork,loopFp]
    nlinarith only [pad]
  have item (V : Change d) (h : SlideSteps.Ledger) (i len : ℕ) (il : i ≤ d) (lenD : len ≤ d)
      (hit : SlideArena.Prefix (h.calls++(moveAt o D V i len false).calls) hist)
      (cost : h.ops+(moveAt o D V i len false).localOps ≤ whole.localOps+1)
      (peak : max h.peak (moveAt o D V i len false).peak ≤ whole.peak)
      (go : ShortMoveBody w D l V h.calls i len false) :
      SweepMoveRun w o (SlideVisitV2.sweepMoveText s.code) D k v V h i len := by
    let rm := SlideArena.moveRoom o D V l h.calls i len false hit
    let g := SlideArena.moveLayout l h.calls len false rm
    have childRun := recoverPaid (SlideVisitV2.move o s g D V i false (SlideVisitV2.atMove provider D V false hit)) (go rm)
    exact InstallWindow.ofPFrag (sweepMoveP w o s provider l D V h top i len bd lenD hit endAt mw dw
      (kd.trans_lt dw) (il.trans_lt dw) ((Nat.size_le_size cost).trans bb) ((Nat.size_le_size peak).trans pw) childRun)
  have first := item U e 0 q (Nat.zero_le _) (Nat.sub_le ..) both.left
    (by change 0+a.localOps ≤ _; omega) (by change max 0 a.peak ≤ _; omega) left
  have second := item a.out (e.afterRun a) q (d-q) (Nat.sub_le ..) (Nat.sub_le ..) both
    (by change 0+a.localOps+b.localOps ≤ _; omega) (by change max (max 0 a.peak) b.peak ≤ _; omega) right
  have visits : max (k-1) q-q+1=1 := by dsimp [q,k,half]; omega
  have state := occ.height ad.independent hq hk (basic_exact _)
  have ht := Nat.mul_le_mul_right ((d+3)*(2*d+1)) (Nat.sub_le f (n+1))
  have wc := (stateWidths D ad U (C5.SlideState.mono state (Nat.add_le_add_left ht _))).2.1
  have cw : width (FasterSVP.GDD26.intMatrixRat U)  ≤  (w.env 0).width := wc.trans ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega : 0 < m+d+2) (by decide : 109 ≤ 256))).trans wid)
  intro u hu
  obtain ⟨x,i,openSweep,_,_,start⟩ := sweepOpenP w l D U z.calls visit.left top
    (by change SlideArena.sweepFp l+96+96<w.hi at endAt; omega) dw (kd.trans_lt dw)
    (C5.Widths.change_plane_of_width U cw) u hu
  obtain ⟨y,h,body,_⟩ := sweepControllerP w o _ D k v U e (by have := l.high; omega)
    (by have sq := Nat.le_mul_self (m+d+2); rw [pow_two] at pad; omega) kd first (by rw [visits]; exact ⟨second,trivial⟩) x start
  exact ⟨y,i+(h+0),SlideLink.steps SlideSweepFrame.openTexts _ (openSweep.seq (body.seq (Steps.skip _ _)))⟩

theorem shortVisits_of_threeMoves (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d)
    (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child)
    (w : Window) (fit : (shortBudget₂ child D).fits w) (moves : ShortTourMoves D child high w) :
    ShortVisitParts D child high w := by
  apply shortVisitParts_of_moves D large ad child high w ((shortBudget₂_covers child D).fits fit)
  intro o k l n U z occ p ix past room a
  obtain ⟨left,right,dual⟩ := moves n U z occ
  exact ⟨sweepFromTwo basic D large ad child high w fit occ left right,dual room⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
