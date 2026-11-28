import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBasic
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunFinalBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunParts
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageProjection

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage Preprocessing FasterSVP.GDD26
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

structure FinalData (w : Window) {m d} (B : Mat m d) (k : ℕ) : Prop where
  amount : measure (@basicMV) B k ≤ (w.env 0).width
  head : width (intMatrixRat (slide (@basicMV) B k).out)+zwidth (basicMV (projected (@basicMV) B k)).out+d ≤ (w.env 0).width
  dot : 1+d*(2*(width B+width (intMatrixRat (slide (@basicMV) B k).out))+1) ≤ (w.env 0).width
  gram : Kern.Widths m (gramData (transformed (@basicMV) B k)) (w.env 0).width

theorem finalData {m d} (B : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible B)
    (child : ℕ) {w : Window} (fit : (shortBudget child B).fits w) : FinalData w B (half d) := by
  have wi : shortWords m d (width B)+_+2 ≤ (w.env 0).width := fit.2
  have h := (short_final_words B large ad).trans (by omega : shortWords m d (width B) ≤ (w.env 0).width)
  exact ⟨by omega,by omega,by omega,⟨by unfold gramData; omega,by omega,by omega,by omega,by omega⟩⟩

private theorem projectHistory {m d k} (w : Window) (B : Mat m d)
    (l : Layout m d k (C5.slide (@basicMV) B k).calls) (x : Low)
    (run : ∃ fee, Top.PRule w (seqs projectTexts) (projectArea l)
      (reg 3 l.fp :: sourceWords l B (C5.slide (@basicMV) B k).out)
      [SlideMemory.basis l.cp (transformed (@basicMV) B k),SlideMemory.basis l.hp (projected (@basicMV) B k)] fee) :
    ∀ u, WithHistory l (live l x B (C5.slide (@basicMV) B k)) (C5.slide (@basicMV) B k).calls u →
      ∃ v n, Steps w (seqs projectTexts) u v n ∧ SameOutside (projectArea l) u v ∧
        WithHistory l (planes l (@basicMV) B++live l x B (C5.slide (@basicMV) B k))
          (C5.slide (@basicMV) B k).calls v := by
  obtain ⟨fee,path⟩ := run
  obtain ⟨budget,old⟩ := uniformPaid (projectStage (@basicMV) B l x)
  intro u hu
  have input : Known (reg 3 l.fp :: sourceWords l B (C5.slide (@basicMV) B k).out) u := by
    apply Journal.read (j := Journal.entry (live l x B (C5.slide (@basicMV) B k)))
      (fun _ hit => known_of_mem hu.1 hit)
    slide_read_sources
  obtain ⟨v,n,st,_,frame,_⟩ := path u input
  obtain ⟨z,_,ref,_,_,out⟩ := old budget.window budget.fits_window u hu
  obtain rfl : v=z := uniqueMemory st ref
  exact ⟨v,n,st,frame,out⟩

private theorem projectIn {m d} (B : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible B)
    (child : ℕ) (high : 257<child) {w : Window} (fit : (shortBudget child B).fits w) :
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    let r := slide (@basicMV) B k
    ∀ u, WithHistory l (live l low B r) r.calls u → ∃ v n, Steps w (seqs projectTexts) u v n ∧
      SameOutside (projectArea l) u v ∧ WithHistory l (planes l (@basicMV) B++live l low B r) r.calls v := by
  intro k l r
  apply projectHistory
  have data := finalData B large ad child fit
  have amount := data.amount
  let C := transformed (@basicMV) B k
  let A := width B+width (intMatrixRat r.out)
  change width B+width C+_+width (intMatrixRat r.out)+_ ≤ (w.env 0).width at amount
  obtain ⟨pad,mh,dh,_,_⟩ := short_window_room B child high ad w fit
  change l.work+672+100*(m+d+2)^2 ≤ w.hi at pad
  obtain ⟨hq,hk,kd⟩ := SlideOracleV2.half_range large
  obtain ⟨lll,blk⟩ := numerical_offset (N := m+d) l (by omega) (by omega) (show k ≤ m+d by omega)
  have unit := (slide_stopped (@basicMV) B ad.independent k hq hk (basic_exact _)).1
  have rank : FullColRank C := fullColRank_mul_intMatrix B ad.independent r.out unit
  apply projectP w l B r.out A (gramData C) (ad.positive) mh dh (show k < w.hi by omega) (show 2*k ≤ w.hi by nlinarith)
    (lll.trans_le (by omega)) (blk.trans_le (by omega))
    (C5.Widths.entry_of_width B (Nat.le_add_right ..))
    (C5.Widths.entry_of_width (intMatrixRat r.out) (Nat.le_add_left ..)) (by dsimp [A]; omega) data.dot
    (C5.Widths.entry_of_width C (by omega)) data.gram (gram_operands C rank)

private theorem finalQueryWork {m d} (B : Mat m d) (k : ℕ) :
    (query (@basicMV) (SlideShort.projected (@basicMV) B k)).work ≤ (shortVia (@basicMV) B k).work := by
  rw [C5.shortVia,Run.work_bind,Run.work_bind]
  simp only [C5.ArithmeticProof.matRead]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)

theorem shortFinalAsk (basic : SlideOracleV2.BasicResources) {m d} (B : Mat m d)
    (large : 4≤d) (ad : SlideOracleV2.Admissible B) (child : ℕ) (high : 257<child)
    (w : Window) (fit : (shortBudget child B).fits w) :
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    let r := slide (@basicMV) B k
    let H := projected (@basicMV) B k
    let s := SlideOracleV2.basicProvider basic
    BasicIn w l.work H →
      Top.PFrag w (SlideAskV2.ask s 0 5 20 21) (SlideAskV2.area s l.ask H 21)
        (WithHistory l (planes l (@basicMV) B++live l low B r) r.calls)
        (WithHistory l (afterAsk (@basicMV) B l low) (r.calls++[SlideHistory.record (@basicMV) H]))
        ((query (@basicMV) H).work+SlideOracleV2.extra H+SlideAsk.overhead H (basicMV H).out) := by
  intro k l r H s call
  obtain ⟨hq,hk,kd⟩ := SlideOracleV2.half_range large
  have allowed := SlideOracleV2.short_head_input (@basicMV) B ad k hq hk (basic_exact _)
  have geom : l.work+672+100*(m+d+2)^2+64*2^k*(m+d+2)^2 ≤ w.hi := (short_layout_room B child high ad).trans fit.1
  have basicRoom : l.work+64*2^k*(m+k+2)^2 ≤ w.hi := by
    have sq : 64*2^k*(m+k+2)^2 ≤ 64*2^k*(m+d+2)^2 := by gcongr
    omega
  have area := (SlideOracleV2.basic_heap_bound l.work m k).trans basicRoom
  have top : l.work+100*(m+d+2)^2 ≤ w.hi := by omega
  have spot : l.work+2*(m*k) < w.hi := by nlinarith
  obtain ⟨_,dim,dh,_,wi⟩ := short_window_room B child high ad w fit
  have twice : 2*k < w.hi := by nlinarith
  have wq := (Nat.size_le_size (finalQueryWork B k)).trans ((short_work_bits B large ad).trans wi)
  obtain ⟨bill,pk⟩ := short_final_ledger B large ad child fit
  have bill' := (Nat.size_le_size (Nat.le_add_right (r.localOps+(C5.query (@basicMV) H).localOps)
    (arithmeticFee (SlideShort.measure (@basicMV) B k)))).trans bill
  have widths := (finalData B large ad child fit).amount
  change width B+width (transformed (@basicMV) B k)+width H+width (intMatrixRat r.out)+zwidth (basicMV H).out ≤ _ at widths
  have wh : width H ≤ (w.env 0).width := by omega
  have wz : zwidth (basicMV H).out ≤ (w.env 0).width := by omega
  have cnt : r.calls.length+1 < w.hi := by
    have de : l.desc+5*(r.calls.length+1) ≤ l.data := l.descEnd
    have dat : l.data ≤ l.work := by short_layout l
    omega
  have lowFit : LowFits w SlideShort.low :=
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨fee,path⟩ := basicAskIn basic w l.ask H allowed call area SlideShort.low
    0 5 20 21 r.localOps r.peak r.calls.length (by decide) (by decide) (by decide) (by decide) (by decide)
    dim twice spot cnt lowFit wq bill' pk wh wz
  apply recoverPaid (SlideSelectedV2.finalAsk (@basicMV) s B l SlideShort.low ad hq hk (basic_exact _))
  intro u hu
  apply (InstallWindow.ofPFrag path).safety u
  apply Journal.read (j := Journal.entry (SlideShort.planes l (@basicMV) B++SlideShort.live l SlideShort.low B r))
    (fun _ hit => known_of_mem hu.1 hit)
  slide_read_sources

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
