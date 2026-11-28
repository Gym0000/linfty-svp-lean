import LinftySVP.Layered.Impl.ReduceBasis.ShortPagePrefix
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLoop
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLoopTransfer

/-! The canonical slide body, down to the visits of its one-tour text. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort SlideInner SlideInvoke
set_option maxHeartbeats 1300000

private theorem loop_words {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257<fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let r := slideLoop (@exactMV) B k (bitsOfVolume B k+1) 1
    ∀ w, (Placements.pageBudget a fp 0).fits w →
      (r.localOps+1).size ≤ (w.env 0).width ∧
      ReportFits w (initialDebit B k) (width B+bitsOfVolume B k) (loopReport l r) := by
  intro B k l r w fit
  let R := slide (@exactMV) B k
  let q := query (@exactMV) (projected (@exactMV) B k)
  have eq := slideModel (@exactMV) B k
  change R = ⟨r.out,initialDebit B k+r.localOps,r.calls,max (width B+bitsOfVolume B k) r.peak⟩ at eq
  have cost := congrArg Run.localOps eq
  have peak := congrArg Run.peak eq
  have logs := congrArg Run.calls eq
  have pos : 0 < initialDebit B k := by unfold initialDebit arithmeticFee; positivity
  obtain ⟨sum,pk⟩ := suffix_ledger reach j large
  have wide := std_in_page fit
  have wk : R.localOps.size ≤ (w.env 0).width := (Nat.size_le_size
    (show R.localOps ≤ R.localOps+q.localOps+arithmeticFee (measure (@exactMV) B k) by omega)).trans (sum.trans wide)
  have peakW := (Nat.size_le_size (le_max_left R.peak q.peak)).trans (pk.trans wide)
  change R.localOps=initialDebit B k+r.localOps at cost
  change R.peak=max (width B+bitsOfVolume B k) r.peak at peak
  change R.calls=r.calls at logs
  have top := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at top
  have hi : l.work < w.hi := by
    have z : 0 < 100*(a.n+2)^2 := by positivity
    omega
  have desc : l.rp < w.hi := by short_layout l
  have dat : l.zp < w.hi := by short_layout l
  change l.desc+5*R.calls.length < w.hi at desc
  change l.data+SlidePort.wordsUsed R.calls < w.hi at dat
  rw [logs] at desc dat
  exact ⟨(Nat.size_le_size (by omega : r.localOps+1 ≤ R.localOps)).trans wk,
    ⟨cost ▸ wk,peak ▸ peakW,Top.abBelow desc,Top.abBelow dat,Top.abBelow (by omega : r.calls.length < w.hi),Nat.zero_le _⟩⟩

private theorem initialChangeWord (w : Window) (d : ℕ) (high : 256 < w.hi) :
    ∀ i, bits (SlideWire.word (SlideWire.changeGrid (1 : Change d)) i) ≤ (w.env 0).width := by
  apply Top.wordBits
  intro i j
  by_cases eq : j=i <;> simp [SlideWire.changeGrid,Matrix.one_apply,eq]
  all_goals (repeat' apply And.intro) <;> first
    | exact Nat.zero_le _
    | exact Top.bitsBelow (by omega : 1<w.hi)
    | exact Top.abBelow (by omega : 1<w.hi)

theorem slide_page_of_tours (s : SlideOracleV2.Interface (@exactMV)) {a : Input} {A : RationalBasis a.n}
    (reach : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257<fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let f := bitsOfVolume B k+1
    let top := SlideVisitV2.innerTop s l
    (∀ w, (Placements.pageBudget a fp 0).fits w → TourWindows w (@exactMV) B k (view l B f top)
      (SlideVisitV2.oneTourText s.code) f 1 emptyLedger) →
    Placements.RunsInPage a fp (SlideSelectedV2.slideText s.code) (SlideMemory.Known (childInputs l B)) := by
  intro B k l f top visits w fit u hu
  let R := slide (@exactMV) B k
  let r := slideLoop (@exactMV) B k f 1
  let hi := SlideVisitV2.ceiling s R.calls
  let cost := SlideVisitV2.tourCharge (@exactMV) B l
  let cp := loopFp l
  let xs := loopWires l f
  let crest := width B+bitsOfVolume B k
  let stays := savedWords l.work cp low++[field l.work 12 (initialDebit B k),field l.work 13 crest]
  have calls : r.calls=R.calls := by dsimp only [R]; rw [slideModel]
  have hit : SlideArena.Prefix (emptyLedger.calls++r.calls) R.calls := ⟨[],(List.append_nil _).trans calls⟩
  obtain ⟨hq,hk,kd⟩ := block_range large
  have measured := SlideVisitV2.measured (@exactMV) s (SlideVisitV2.visit s B (SlideOracleV2.round_suffix A reach.1.1 j) hq hk (mv_exact _))
    B l f top ((SlideVisitV2.bounded l hi).mono ((le_max_right ..).trans (le_max_right ..))) f 1 emptyLedger hit
  have topEnd := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at topEnd
  have pad : 4 ≤ (a.n+2)^2 := Nat.pow_le_pow_left (show 2 ≤ a.n+2 by omega) 2
  have room : cp+96 < w.hi := by dsimp only [cp,loopFp]; omega
  have dim : a.n < w.hi := by nlinarith
  have kh : k < w.hi := by omega
  have fuel : f ≤ page a.n a.S := fuel_in_page reach j k
  have pageEnd : fp+page a.n a.S ≤ w.hi := fit.1
  obtain ⟨v,i,enter,_,_,setup⟩ := inner_prefix_page reach j large fp high w fit u hu
  have entry := loopTransferP w l f dim (by omega) kh (by omega) room
  let source := [reg 3 l.work,field l.work 11 cp]++low.regs++
    [field l.work 0 a.n,field l.work 1 (a.n-j.val),field l.work 2 l.bp,field l.work 10 l.up,
     field l.work 5 k,field l.work 18 f,field l.work 10 l.up,field l.work 14 l.desc,field l.work 15 l.data,field l.work 16 0]
  let passed := [reg 3 cp,field cp 11 (loopWork l),field cp 0 a.n,field cp 1 (a.n-j.val),field cp 2 l.bp,
    field cp 3 l.up,field cp 5 k,field cp 9 f,field cp 10 l.up,field cp 14 l.desc,field cp 15 l.data,field cp 16 0]
  change Top.PRule w _ (SlideInvoke.prepArea cp) source (passed++savedWords l.work cp low) 91 at entry
  obtain ⟨v',n,save,_,fr,marshalled⟩ := entry v (Journal.read (j := Journal.entry (prepared l B))
    (fun _ hit => known_of_mem setup hit) (by slide_read_sources))
  have written := Journal.record (j := Journal.entry (prepared l B)) (fun _ hit => known_of_mem setup hit) fr marshalled
  have input : SlideMemory.Known (loopEntry l B f (1 : Change (a.n-j.val))) v' := by
    apply Journal.read written
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals dsimp only [cp] at *; inner_call_bounds l
  have saved : SlideMemory.Known stays v' := by
    apply Journal.read written
    slide_read_sources
    all_goals apply (park_scalar ..).mpr; dsimp only [cp] at *; inner_call_bounds l
  obtain ⟨ledger,rwds⟩ := loop_words reach j large fp high w fit
  have count : r.calls.length ≤ R.calls.length ∧ SlidePort.wordsUsed r.calls ≤ SlidePort.wordsUsed R.calls := by
    rw [calls]; exact ⟨le_rfl,le_rfl⟩
  have ready := loopP w (@exactMV) s.code l B f top (1 : Change (a.n-j.val)) room (by omega) (Top.abBelow (by omega))
    (initialChangeWord w _ (by omega)) count
    cost measured (visits w fit) ledger
  obtain ⟨z,h,loopStep,_,frame,out⟩ := ready v' input
  have keep : Safe (loopArea l top) stays := by
    simp only [stays,savedWords,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply (park_scalar ..).mpr; dsimp only [cp] at *; inner_call_bounds l
  let back := loopReturn l r++stays
  have atReturn : SlideMemory.Known back z := (known_append _ _ _).mpr ⟨out.1,transport keep frame saved⟩
  have lo : LowFits w low := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  have finish := resumeP w false l.work cp (initialDebit B k) crest (by short_layout l) le_rfl room low (loopReport l r) lo rwds
  obtain ⟨out',j',res,_,_,_⟩ := finish z (Journal.read (j := Journal.entry back) (fun _ hit => known_of_mem atReturn hit)
    (by slide_read_sources))
  let code := SlideCalls.invoke (SlideVisitV2.slideLoopText s.code) [(0,0),(1,1),(2,2),(3,10),(5,5),(9,18),(10,10)]
  have call : Steps w code v out' (n+(h+j')) := SlideLink.steps (transferTexts xs) _ (save.seq (loopStep.seq res))
  exact ⟨out',i+((n+(h+j'))+0),SlideLink.steps SlideInner.texts _ (enter.seq (call.seq (Steps.skip w out')))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
