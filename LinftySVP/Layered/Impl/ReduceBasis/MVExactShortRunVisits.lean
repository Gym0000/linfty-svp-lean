import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunVirtual
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourVisits
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourOpen
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourDualCall
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSweepInvoke

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner ShortPage
open private loopWords from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunTours

private theorem visitPrefix {m d k n U z} {B : Mat m d}
    (v : TourOccurrence (@basicMV) B k (bitsOfVolume B k+1) (n+1) U z) :
    SlideArena.Prefix (z.calls++(tour (@basicMV) B k U).calls) (slide (@basicMV) B k).calls := by exact v.head.1

/-- Three original machine segments on an actual tour occurrence. The dual
layout uses the prefix after the primal sweep; the comparison sees both logs. -/
def ShortVisitParts {m d} (B : Mat m d) (child : ℕ) (high : 257<child) (w : Window) : Prop :=
  let o : Oracle := @basicMV
  let k := half d
  let l := canonical o (Mapped.shortArgs B) child high
  ∀ n U z, ∀ v : TourOccurrence o B k (bitsOfVolume B k+1) (n+1) U z,
    let p := primalSweep o B k U
    let q := moveAt o B p.out 1 (d-k) true
    let ix := SlideTourFrame.itinerary o B U z.calls (visitPrefix v)
    let past := z.calls++p.calls
    let room := SlideArena.moveRoom o B p.out l past 1 (d-k) true ix
    let a := SlideArena.moveLayout l past (d-k) true room
    InstallWindow.Safety w (SlideVisitV2.primalSweepText Mapped.basicCode)
      (WithHistory l (SlideSweepFrame.inputs l B U z.calls) z.calls) ∧
    InstallWindow.Safety w (SlideVisitV2.moveAtText Mapped.basicCode) (SlideMove.entry a B p.out 1 true) ∧
    InstallWindow.Safety w (seqs SlideTour.bodyTexts)
      (WithHistory l (SlideTourFrame.beforeCompare l B z.calls p q) (past++q.calls))

private theorem visitedBody (basic : SlideOracleV2.BasicResources) {m d} (B : Mat m d) (large : 4≤d)
    (ad : SlideOracleV2.Admissible B) (child : ℕ) (high : 257<child)
    (w : Window) (fit : (shortBudget child B).fits w) (parts : ShortVisitParts B child high w) :
    let o : Oracle := @basicMV
    let k := half d
    let l := canonical o (Mapped.shortArgs B) child high
    ∀ n U z, TourOccurrence o B k (bitsOfVolume B k+1) (n+1) U z →
      InstallWindow.Safety w (SlideVisitV2.tourText Mapped.basicCode)
        (WithHistory l (SlideTourFrame.inputs l B U z.calls) z.calls) := by
  intro o k l n U z visit u hu
  let s := SlideOracleV2.basicProvider basic
  let p := primalSweep o B k U
  let q := moveAt o B p.out 1 (d-k) true
  let top := SlideVisitV2.innerTop s l
  let h := SlideVisitV2.ceiling s ((slide o B k).calls)
  let full := slideLoop o B k (bitsOfVolume B k+1) 1
  have cap : SlideVisitV2.Bound l h top := (SlideVisitV2.bounded l h).mono ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨hq,hk,kd⟩ := SlideOracleV2.half_range large
  have providers := SlideVisitV2.visit s B ad hq hk (basic_exact _)
  have hit := visitPrefix visit
  have ix := SlideTourFrame.itinerary o B U z.calls hit
  let past := z.calls++p.calls
  let a := SlideArena.moveLayout l past (d-k) true (SlideArena.moveRoom o B p.out l past 1 (d-k) true ix)
  obtain ⟨sweep,dual,compare⟩ := parts n U z visit
  have sw := recoverPaid (SlideSweepFrame.runCountedV2 o s providers l B U z.calls top cap ix.left) sweep
  have mv := recoverPaid (SlideVisitV2.move o s a B p.out 1 true (SlideVisitV2.atMove providers B p.out true ix)) dual
  obtain ⟨_,ops,pk⟩ := visit.head
  rw [SlideTourFrame.model] at ops pk
  change z.ops+(p.localOps+q.localOps+_) ≤ full.localOps at ops
  change max z.peak (max (max p.peak q.peak) _) ≤ full.peak at pk
  obtain ⟨bill,report⟩ := loopWords B large ad child high w fit
  have peak : full.peak.size ≤ (w.env 0).width :=
    (Nat.size_le_size (le_max_right (width B+bitsOfVolume B k) full.peak)).trans report.peak
  obtain ⟨pad,hm,hd,_,_⟩ := short_window_room B child high ad w fit
  have frame : SlideArena.sweepFp l+96 < w.hi := by
    simp only [SlideArena.sweepFp,SlideArena.tables,SlideTour.Tables.work,SlideTour.Tables.right,
      SlideTour.Tables.left,SlideTour.Tables.y,SlideTour.Tables.x,SlideTour.Tables.q,loopWork,loopFp]
    nlinarith
  have begin := tourOpenP w l B U z.calls hit.left (show SlideArena.sweepFp l < w.hi by omega)
    hm hd (show k < w.hi by omega)
  have first := invokeSweepP w o _ l B U z.calls _ _ ix.left frame hm hd (show k < w.hi by omega)
    ((Nat.size_le_size (show p.localOps ≤ full.localOps+1 by omega)).trans bill)
    ((Nat.size_le_size (show p.peak ≤ full.peak by omega)).trans peak) sw
  have last := dualMoveCallP w o s l B z.calls p ix frame hm hd
    ((Nat.size_le_size (show p.localOps+q.localOps ≤ full.localOps+1 by omega)).trans bill)
    ((Nat.size_le_size (show max p.peak q.peak ≤ full.peak by omega)).trans peak) mv
  obtain ⟨v,i,st,_,_,opened⟩ := begin u hu
  obtain ⟨v',j,step,_,_,swept⟩ := first v opened
  obtain ⟨x,h',ask,_,_,ret⟩ := last v' swept
  obtain ⟨y,h'',test⟩ := compare x ret
  exact ⟨y,i+(j+(h'+h'')),SlideLink.steps (SlideCalls.enterNested::SlideTourFrame.allocs.map SlideFrame.Action.text)
    _ (st.seq (step.seq (ask.seq test)))⟩

theorem shortTourWindows_of_visits (basic : SlideOracleV2.BasicResources) {m d} (B : Mat m d)
    (large : 4≤d) (ad : SlideOracleV2.Admissible B) (child : ℕ) (high : 257<child)
    (w : Window) (fit : (shortBudget child B).fits w) (parts : ShortVisitParts B child high w) :
    ShortTourWindows basic B child high w := by
  let s := SlideOracleV2.basicProvider basic
  let o : Oracle := @basicMV
  let k := half d
  let l := canonical o (Mapped.shortArgs B) child high
  let f := bitsOfVolume B k+1
  let top := SlideVisitV2.innerTop s l
  let full := slideLoop o B k f 1
  let hist := (slide o B k).calls
  let h := SlideVisitV2.ceiling s hist
  have logs : full.calls=hist := by dsimp only [hist]; rw [slideModel]
  have cap : SlideVisitV2.Bound l h top := (SlideVisitV2.bounded l h).mono ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨hq,hk,kd⟩ := SlideOracleV2.half_range large
  have providers := SlideVisitV2.visit s B ad hq hk (basic_exact _)
  obtain ⟨pad,hm,dh,wf,_⟩ := short_window_room B child high ad w fit
  change l.work+672+100*(m+d+2)^2 ≤ w.hi at pad
  have room : loopWork l+96<w.hi := by simp only [loopWork,loopFp]; omega
  obtain ⟨sum,report⟩ := loopWords B large ad child high w fit
  have wholePeak : full.peak.size ≤ (w.env 0).width :=
    (Nat.size_le_size (le_max_right (width B+bitsOfVolume B k) full.peak)).trans report.peak
  have each (n : ℕ) (U : Change d) (z : SlideSteps.Ledger) (v : TourOccurrence o B k f n U z) :
      TourWindows w o B k (view l B f top) (SlideVisitV2.oneTourText s.code) n U z := by
    induction n generalizing U z with
    | zero => trivial
    | succ n ih =>
      let r := tour o B k U
      obtain ⟨log,ops,pk⟩ := v.head
      have hit : SlideArena.Prefix (z.calls++r.calls) hist := logs ▸ log
      have sweep := SlideSweepFrame.runCountedV2 o s providers l B U z.calls top cap
        (SlideTourFrame.itinerary o B U z.calls hit).left
      have tour := SlideTourFrame.fromSweepV2 o s providers l B U z.calls top _ cap hit sweep
      have run := recoverPaid tour ((visitedBody basic B large ad child high w fit parts) n U z v)
      constructor
      · apply oneTourP w o s.code l B f (n+1) U (SlideFuel.withCredit z) top _ cap.frames room hm
          dh (kd.trans_lt dh) (Top.abBelow (lt_of_le_of_lt v.remaining.1 wf)) _ _ hit run
        · change (z.ops+1+r.localOps).size ≤ _
          exact (Nat.size_le_size (by change z.ops+r.localOps ≤ full.localOps at ops; omega :
            z.ops+1+r.localOps ≤ full.localOps+1)).trans sum
        · exact (Nat.size_le_size pk).trans wholePeak
      · intro yes; exact ih _ _ (v.next yes)
  exact each f 1 emptyLedger .first

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
