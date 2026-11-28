import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAskPrepare
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAskCommit
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageOracle
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMeters

/-! The actual final ask, including both input copies, the certified child,
durable history append, register restoration and ledger collection. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideAsk
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic
open private SlideAskV2.queryArea_sub from LinftySVP.Layered.Impl.ReduceBasis.SlideAskV2

theorem askP {m d} (s : SlideOracleV2.Interface (@exactMV)) (w : Window) (a : Input) (fp : ℕ)
    (fit : (Placements.pageBudget a fp 0).fits w) (l : SlideAsk.Layout m d) (B : Mat m d)
    (ad : SlideOracleV2.Admissible B) (child : ChildFits s a fp l.work B) (x : Low)
    (ms ds bs os old pk cnt : ℕ) (hm : ms<12) (hd : ds<12) (hb : bs<40) (ol : 17 ≤ os) (oh : os<40)
    (mb : m<w.hi) (db : 2*d<w.hi) (top : l.work+2*(m*d)<w.hi) (cm : cnt+1<w.hi)
    (low : LowFits w x) (qw : (query (@exactMV) B).work.size ≤ (w.env 0).width)
    (bill : (old+(query (@exactMV) B).localOps).size ≤ (w.env 0).width)
    (peak : (max pk (query (@exactMV) B).peak).size ≤ (w.env 0).width)
    (bw : width B ≤ (w.env 0).width) (zw : zwidth (exactMV B).out ≤ (w.env 0).width) :
    ∃ fee, Top.PRule w (SlideAskV2.ask s ms ds bs os) (SlideAskV2.area s l B os)
      (inputs l B x ms ds bs old pk cnt)
      (returned B (exactMV B).out x l.fp l.rp l.dst (exactMV B).work old pk
        (query (@exactMV) B).localOps (query (@exactMV) B).peak cnt os) fee := by
  have hf := l.high
  have fe := l.frameEnd
  have rh := l.header.high
  have rs := l.header.separated
  have zs := l.payload.separated
  have endData := l.payload.ending
  have order := l.order
  change l.rp+5 ≤ l.fp ∨ l.fp+96 ≤ l.rp at rs
  change l.dst+(d+2*(m*d)) ≤ l.fp ∨ l.fp+96 ≤ l.dst at zs
  obtain ⟨fa,first⟩ := prepareAskP w l B x ms ds bs old pk cnt hm hd hb mb db top low (C5.Widths.plane_of_width B bw)
  let middle := queryInParent s B ad a fp l.rp l.dst l.work (⟨rh,order,by omega⟩) child w fit top mb (by omega) qw
    (C5.Widths.entry_of_width B bw) (fun i => (C5.Widths.coeff_word _ i).trans zw)
  have call := middle.weaken (fun _ h => h) (fun _ _ _ _ h => h)
    (SlideAskV2.queryArea_sub s l B) le_rfl
  obtain ⟨fb,last⟩ := commitAskP w B (exactMV B).out x l.fp l.rp l.dst l.work (exactMV B).work old pk
    (query (@exactMV) B).localOps (query (@exactMV) B).peak cnt ms ds os l.header.toApart l.payload.toApart
    hf order hm hd ol oh (by omega) (by omega) cm mb (by omega) low bill peak
  eapply Exists.intro
  apply Top.beginP
  apply Top.advanceListP (ts := prepareTexts ms ds bs) first
  · slide_read_sources
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  apply Top.advanceP call
  · slide_read_sources
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  apply last.weaken _ (fun _ _ _ _ h => h) Finset.subset_union_right le_rfl
  intro v state
  apply Journal.read state
  slide_read_sources
  all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
  all_goals (simp only [SlideAskV2.oracleArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_Ico] at *; omega)

theorem short_query_work {m d} (B : Mat m d) (k : ℕ) :
    (query (@exactMV) (SlideShort.projected (@exactMV) B k)).work ≤ (shortVia (@exactMV) B k).work := by
  rw [C5.shortVia,Run.work_bind,Run.work_bind]
  simp only [C5.ArithmeticProof.matRead]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)

theorem final_ask_page {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257 < fp) (s : SlideOracleV2.Interface (@exactMV)) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let r := C5.slide (@exactMV) B k
    let H := SlideShort.projected (@exactMV) B k
    ChildFits s a fp l.work H → ∀ w, (Placements.pageBudget a fp 0).fits w →
      Top.PFrag w (SlideAskV2.ask s 0 5 20 21) (SlideAskV2.area s l.ask H 21)
        (SlideShort.WithHistory l (SlideShort.planes l (@exactMV) B++SlideShort.live l SlideShort.low B r) r.calls)
        (SlideShort.WithHistory l (SlideShort.afterAsk (@exactMV) B l SlideShort.low) (r.calls++[SlideHistory.record (@exactMV) H]))
        ((query (@exactMV) H).work+SlideOracleV2.extra H+SlideAsk.overhead H (exactMV H).out) := by
  intro B k l r H child w fit
  obtain ⟨hq,hk,kd⟩ := block_range large
  have ad := SlideOracleV2.round_suffix A reach.1.1 j
  have allowed := SlideOracleV2.short_head_input (@exactMV) B ad k hq hk (mv_exact _)
  have top := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at top
  have kn : k ≤ a.n := kd.trans (Nat.sub_le ..)
  have spot : l.work+2*(a.n*k)<w.hi := by nlinarith
  have cnt : r.calls.length+1 < w.hi := by
    have de := l.descEnd
    change l.desc+5*(r.calls.length+1) ≤ l.data at de
    have dat : l.data ≤ l.work := by short_layout l
    nlinarith
  have wide := std_in_page fit
  have wq := ((Nat.size_le_size (short_query_work B k)).trans (Placements.short_work_std reach j large)).trans wide
  obtain ⟨bill,pk⟩ := suffix_ledger reach j large
  have bill' := (Nat.size_le_size (Nat.le_add_right (r.localOps+(C5.query (@exactMV) H).localOps)
    (arithmeticFee (SlideShort.measure (@exactMV) B k)))).trans (bill.trans wide)
  obtain ⟨wh,wz,_⟩ := suffix_widths reach j large
  have low : LowFits w SlideShort.low := ⟨by exact Nat.zero_le _,by exact Nat.zero_le _,by exact Nat.zero_le _,
    by exact Nat.zero_le _,by exact Nat.zero_le _,by exact Nat.zero_le _⟩
  obtain ⟨fee,path⟩ := askP s w a fp fit l.ask H allowed child SlideShort.low 0 5 20 21 r.localOps r.peak r.calls.length
    (by decide) (by decide) (by decide) (by decide) (by decide) (by nlinarith)
    (show 2*k < w.hi by nlinarith) spot cnt low wq bill' (pk.trans wide)
    ((C5.Widths.std wh (by decide)).trans wide) ((C5.Widths.std wz (by decide)).trans wide)
  apply recoverPaid (SlideSelectedV2.finalAsk (@exactMV) s B l SlideShort.low ad hq hk (mv_exact _))
  intro u hu
  apply (InstallWindow.ofPFrag path).safety u
  apply Journal.read (j := Journal.entry (SlideShort.planes l (@exactMV) B++SlideShort.live l SlideShort.low B r))
    (fun _ hit => known_of_mem hu.1 hit)
  slide_read_sources

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
