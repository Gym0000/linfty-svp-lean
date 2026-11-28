import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortComparePlanes
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunVisits

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideInner SlideShort ShortPage Preprocessing FasterSVP.GDD26
open C5.Widths
open private C5.SlideState C5.SlideState.mono C5.move_columns from LinftySVP.Layered.Proofs.C5.Cost
open private C5.moveAt_unit from LinftySVP.Layered.Proofs.C5.Slide
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords
open private loopWords from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunTours
open private visitPrefix from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunVisits
open private ShortPage.move_limits from LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow

private theorem stateWidths {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) (U : Change d)
    (st : C5.SlideState B U (2*width B+(bitsOfVolume B (half d)+1)*((d+3)*(2*d+1)))) :
    let W := (m+d+2)^109*(width B+2)
    width (applyChange B U) ≤ W ∧ width (intMatrixRat U) ≤ W ∧ gramData (applyChange B U) ≤ W := by
  intro W
  let x := m+d+2
  have hx : 2≤x := by dsimp only [x]; omega
  have hm : m≤x := by dsimp only [x]; omega
  have hd : d≤x := by dsimp only [x]; omega
  have pair (e : ℕ) (bw : width B ≤ x^e) := shortStatePowers hx B ad U st hm hd bw
  refine ⟨linearize (k := 108) hx _ (fun e bw => raise hx (pair e bw).1 (by omega)),
    linearize (k := 108) hx _ (fun e bw => raise hx (pair e bw).2 (by omega)),?_⟩
  apply linearize (k := 108) hx
  intro e bw
  exact gram_data_power hx _ hm hd (pair e bw).1

private theorem candidateWordRoom (m d w : ℕ) :
    let W := (m+d+2)^109*(w+2)
    1+(m+d+1)*(3*W+7) ≤ shortWords m d w := by
  intro W
  let x := m+d+2
  have hx : 2≤x := by dsimp only [x]; omega
  have pos : 1≤W := by change 0 < (m+d+2)^109*(w+2); positivity
  calc
    _ ≤ 1+x*(3*W+7) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by dsimp [x]; omega)) _
    _ ≤ x^6*W := by
      generalize W=t at pos ⊢
      obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le pos
      rw [hy]; ring_nf; omega
    _ = x^(6+109)*(w+2) := by dsimp only [W,x]; rw [pow_add,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0<x) (by decide : 6+109≤256))

/-- Comparison is available even for the last, unaccepted dual candidate. -/
theorem shortCandidateVisit {m d} (B : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible B)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget child B).fits w)
    {n U z} (occ : TourOccurrence (@basicMV) B (half d) (bitsOfVolume B (half d)+1) (n+1) U z) :
    let o : Oracle := @basicMV
    let k := half d
    let l := canonical o (Mapped.shortArgs B) child high
    let p := primalSweep o B k U
    let q := moveAt o B p.out 1 (d-k) true
    InstallWindow.Safety w (seqs SlideTour.bodyTexts)
      (WithHistory l (SlideTourFrame.beforeCompare l B z.calls p q) ((z.calls++p.calls)++q.calls)) := by
  intro o k l p q u hu
  let a := SlideArena.tables l
  let r := d-k
  let f := bitsOfVolume B k+1
  let g := (d+3)*(2*d+1)
  let b := 2*width B+(f-(n+1))*g
  obtain ⟨hr,hk,kd⟩ := SlideOracleV2.half_range large
  have inside : 1+r≤d := by dsimp only [r] at *; omega
  have start := occ.height ad.independent hr hk (basic_exact _)
  have sw : C5.SlideState B p.out (b+(d+2)*(2*d+1)) := sweep_state o B ad.independent hr hk (basic_exact _) U start
  have active : C5.SlideState B q.out ((b+(d+2)*(2*d+1))+(2*d+1)) :=
    ⟨C5.moveAt_unit _ B p.out sw.1 inside true,C5.move_columns _ B ad.independent p.out sw.1 sw.2 1 r inside
      (by omega) le_rfl (basic_exact _) true⟩
  have pad := Nat.mul_le_mul_right g (show f-(n+1)+1≤f by omega)
  rw [Nat.add_mul,one_mul] at pad
  have step : (d+2)*(2*d+1)+(2*d+1)=g := by dsimp only [g]; ring
  have bound : b+(d+2)*(2*d+1)+(2*d+1) ≤ 2*width B+f*g := by dsimp only [b]; omega
  obtain ⟨wx,wp,gx⟩ := stateWidths B ad p.out (C5.SlideState.mono sw (by change _ ≤ 2*width B+f*g; omega))
  obtain ⟨wy,wq,gy⟩ := stateWidths B ad q.out (C5.SlideState.mono active bound)
  obtain ⟨space,mh,dh,_,widths⟩ := short_window_room B child high ad w fit
  have geom : a.work+100*(m+2)^2 ≤ w.hi := by
    dsimp only [a,SlideArena.tables,SlideTour.Tables.work,SlideTour.Tables.right,SlideTour.Tables.left,
      SlideTour.Tables.y,SlideTour.Tables.x,SlideTour.Tables.q,loopWork,loopFp]
    nlinarith only [space]
  have lim := (ShortPage.move_limits a.work le_rfl (ad.columns_le_rows) (Nat.zero_le m)).1.trans_le geom
  let full := slideLoop o B k f 1
  obtain ⟨sum,report⟩ := loopWords B large ad child high w fit
  have peak : full.peak.size ≤ (w.env 0).width :=
    (Nat.size_le_size (le_max_right (width B+bitsOfVolume B k) full.peak)).trans report.peak
  obtain ⟨_,ops,pk⟩ := occ.head
  rw [SlideTourFrame.model] at ops pk
  let cost := arithmeticFee (width (applyChange B p.out)+width (applyChange B q.out))
  change z.ops+(p.localOps+q.localOps+cost)≤full.localOps at ops
  change max z.peak (max (max p.peak q.peak) _)≤full.peak at pk
  have base := Nat.le_mul_of_pos_left (width B+2) (by positivity : 0<(m+d+2)^109)
  obtain ⟨_,path⟩ := shortComparePlanes w a B p.out q.out r _ _ (by omega) mh dh lim
    (fullColRank_mul_intMatrix _ ad.independent _ sw.1) (fullColRank_mul_intMatrix _ ad.independent _ active.1)
    ((Nat.le_add_right _ 2).trans base) wp wq wx wy gx gy ((candidateWordRoom m d (width B)).trans widths)
    ((Nat.size_le_size (by omega : max p.peak q.peak≤full.peak)).trans peak)
    ((Nat.size_le_size (by omega : p.localOps+q.localOps+cost≤full.localOps+1)).trans sum)
  apply (InstallWindow.ofPFrag path).safety u
  exact Journal.read (j := Journal.entry (SlideTourFrame.beforeCompare l B z.calls p q))
    (fun _ hit => known_of_mem hu.1 hit) (by slide_read_sources)

/-- The actual sweep and the ensuing dual body suffice for all tour parts. -/
theorem shortVisitParts_of_moves {m d} (B : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible B)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget child B).fits w)
    (moves : let o : Oracle := @basicMV
      let k := half d
      let l := canonical o (Mapped.shortArgs B) child high
      ∀ n U z, ∀ occ : TourOccurrence o B k (bitsOfVolume B k+1) (n+1) U z,
        let p := primalSweep o B k U
        let ix := SlideTourFrame.itinerary o B U z.calls (visitPrefix occ)
        let past := z.calls++p.calls
        let room := SlideArena.moveRoom o B p.out l past 1 (d-k) true ix
        let a := SlideArena.moveLayout l past (d-k) true room
        InstallWindow.Safety w (SlideVisitV2.primalSweepText Mapped.basicCode)
          (WithHistory l (SlideSweepFrame.inputs l B U z.calls) z.calls) ∧
        InstallWindow.Safety w (SlideVisitV2.moveAtText Mapped.basicCode) (SlideMove.entry a B p.out 1 true)) :
    ShortVisitParts B child high w := by
  intro n U z occ
  obtain ⟨sw,mv⟩ := moves n U z occ
  exact ⟨sw,mv,shortCandidateVisit B large ad child high w fit occ⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
