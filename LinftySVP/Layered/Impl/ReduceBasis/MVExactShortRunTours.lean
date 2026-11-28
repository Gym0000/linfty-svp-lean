import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunInner
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunParts
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTrajectory
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCalled

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner SlideInvoke ShortPage
open private ShortPage.initialChangeWord from LinftySVP.Layered.Impl.ReduceBasis.ShortPageTrajectory

private theorem loopWords {m d} (B : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible B)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget child B).fits w) :
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    let r := slideLoop (@basicMV) B k (bitsOfVolume B k+1) 1
    (r.localOps+1).size ≤ (w.env 0).width ∧
      ReportFits w (initialDebit B k) (width B+bitsOfVolume B k) (loopReport l r) := by
  intro k l r
  let R := slide (@basicMV) B k
  have eq : R = ⟨r.out,initialDebit B k+r.localOps,r.calls,max (width B+bitsOfVolume B k) r.peak⟩ := slideModel (@basicMV) B k
  have cost : R.localOps=initialDebit B k+r.localOps := congrArg Run.localOps eq
  have peak : R.peak=max (width B+bitsOfVolume B k) r.peak := congrArg Run.peak eq
  have logs := congrArg Run.calls eq
  have pos : 0 < initialDebit B k := by unfold initialDebit arithmeticFee; positivity
  obtain ⟨wk,peakW⟩ := short_slide_ledger B large ad child fit
  change R.calls=r.calls at logs
  have pad : l.work+672+100*(m+d+2)^2 ≤ w.hi := (short_window_room B child high ad w fit).1
  have hi : l.work<w.hi := by omega
  have desc : l.rp < w.hi := by short_layout l
  have dat : l.zp < w.hi := by short_layout l
  change l.desc+5*R.calls.length < w.hi at desc
  change l.data+SlidePort.wordsUsed R.calls < w.hi at dat
  rw [logs] at desc dat
  exact ⟨(Nat.size_le_size (by omega : r.localOps+1 ≤ R.localOps)).trans wk,
    ⟨cost ▸ wk,peak ▸ peakW,Top.abBelow desc,Top.abBelow dat,Top.abBelow (by omega : r.calls.length < w.hi),Nat.zero_le _⟩⟩

def ShortTourWindows (basic : SlideOracleV2.BasicResources) {m d} (B : Mat m d)
    (child : ℕ) (high : 257<child) (w : Window) : Prop :=
  let k := half d
  let l := canonical (@basicMV) (Mapped.shortArgs B) child high
  let f := bitsOfVolume B k+1
  let s := SlideOracleV2.basicProvider basic
  TourWindows w (@basicMV) B k (view l B f (SlideVisitV2.innerTop s l))
    (SlideVisitV2.oneTourText s.code) f 1 emptyLedger

/-- All loop and call controllers execute in the explicit short budget;
the visit premise follows the actual early-stop trajectory. -/
theorem slideInOfTours (basic : SlideOracleV2.BasicResources) {m d} (B : Mat m d)
    (large : 4≤d) (ad : SlideOracleV2.Admissible B) (child : ℕ) (high : 257<child)
    (w : Window) (fit : (shortBudget child B).fits w) (visits : ShortTourWindows basic B child high w) :
    let s := SlideOracleV2.basicProvider basic
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    ∀ u, Known (childInputs l B) u → ∃ v j, Steps w (SlideSelectedV2.slideText s.code) u v j := by
  intro s k l u hu
  let f := bitsOfVolume B k+1
  let top := SlideVisitV2.innerTop s l
  let R := slide (@basicMV) B k
  let r := slideLoop (@basicMV) B k f 1
  let hi := SlideVisitV2.ceiling s R.calls
  let cp := loopFp l
  let xs := loopWires l f
  let crest := width B+bitsOfVolume B k
  let stays := SlideInvoke.savedWords l.work cp low++[field l.work 12 (initialDebit B k),field l.work 13 crest]
  have cap : SlideVisitV2.Bound l hi top := (SlideVisitV2.bounded l hi).mono ((le_max_right ..).trans (le_max_right ..))
  have calls : r.calls=R.calls := by dsimp only [R]; rw [slideModel]
  have hit : SlideArena.Prefix (emptyLedger.calls++r.calls) R.calls := ⟨[],(List.append_nil _).trans calls⟩
  obtain ⟨hq,hk,kd⟩ := SlideOracleV2.half_range large
  have measured := SlideVisitV2.measured (@basicMV) s (SlideVisitV2.visit s B ad hq hk (basic_exact _))
    B l f top cap f 1 emptyLedger hit
  obtain ⟨pad,dim,dh,fhi,_⟩ := short_window_room B child high ad w fit
  change l.work+672+100*(m+d+2)^2 ≤ w.hi at pad
  have room : cp+96<w.hi := by dsimp only [cp,loopFp]; omega
  have kh : k<w.hi := by omega
  obtain ⟨v,i,enter,_,_,setup⟩ := short_inner_prefix B large ad child high w fit u hu
  have entry := loopTransferP w l f dim dh kh fhi room
  let source := [reg 3 l.work,field l.work 11 cp]++low.regs++
    [field l.work 0 m,field l.work 1 (d),field l.work 2 l.bp,field l.work 10 l.up,
     field l.work 5 k,field l.work 18 f,field l.work 10 l.up,field l.work 14 l.desc,field l.work 15 l.data,field l.work 16 0]
  let passed := [reg 3 cp,field cp 11 (loopWork l),field cp 0 m,field cp 1 (d),field cp 2 l.bp,
    field cp 3 l.up,field cp 5 k,field cp 9 f,field cp 10 l.up,field cp 14 l.desc,field cp 15 l.data,field cp 16 0]
  change Top.PRule w _ (SlideInvoke.prepArea cp) source (passed++SlideInvoke.savedWords l.work cp low) 91 at entry
  obtain ⟨v',n,save,_,fr,marshalled⟩ := entry v (Journal.read (j := Journal.entry (prepared l B))
    (fun _ hit => known_of_mem setup hit) (by slide_read_sources))
  have written := Journal.record (j := Journal.entry (prepared l B)) (fun _ hit => known_of_mem setup hit) fr marshalled
  have input : SlideMemory.Known (loopEntry l B f (1 : Change (d))) v' := by
    apply Journal.read written
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals dsimp only [cp] at *; inner_call_bounds l
  have saved : SlideMemory.Known stays v' := by
    apply Journal.read written
    slide_read_sources
    all_goals apply (park_scalar ..).mpr; dsimp only [cp] at *; inner_call_bounds l
  obtain ⟨ledger,rwds⟩ := loopWords B large ad child high w fit
  have count : r.calls.length ≤ R.calls.length ∧ SlidePort.wordsUsed r.calls ≤ SlidePort.wordsUsed R.calls := by
    rw [calls]; exact ⟨le_rfl,le_rfl⟩
  have ready := loopP w (@basicMV) s.code l B f top (1 : Change (d)) room dh (Top.abBelow fhi)
    (ShortPage.initialChangeWord w _ (by omega)) count
    (SlideVisitV2.tourCharge (@basicMV) B l) measured visits ledger
  obtain ⟨z,h,loopStep,_,frame,out⟩ := ready v' input
  have keep : Safe (loopArea l top) stays := by
    simp only [stays,SlideInvoke.savedWords,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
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

/-- Includes the outer call save and restoration in the same window. -/
theorem calledInOfTours (basic : SlideOracleV2.BasicResources) {m d} (B : Mat m d)
    (large : 4≤d) (ad : SlideOracleV2.Admissible B) (child : ℕ) (high : 257<child)
    (w : Window) (fit : (shortBudget child B).fits w) (visits : ShortTourWindows basic B child high w) :
    let s := SlideOracleV2.basicProvider basic
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    ∀ u, Known (openingOut l B) u → ∃ v j, Steps w (SlideSelectedV2.called s) u v j := by
  intro s k l u hu
  let r := C5.slide (@basicMV) B k
  obtain ⟨pad,dim,dh,_,_⟩ := short_window_room B child high ad w fit
  change l.work+672+100*(m+d+2)^2 ≤ w.hi at pad
  obtain ⟨hq,hk,kn⟩ := SlideOracleV2.half_range large
  obtain ⟨v,i,enter,_,_,hv⟩ := enterSlideP w l B (by omega) dim (by omega) (show k<w.hi by omega) u hu
  have old := ((known_append _ _ _).mp hv).1
  obtain ⟨z,h,middle⟩ := slideInOfTours basic B large ad child high w fit visits v old
  obtain ⟨b,run⟩ := uniformPaid (SlideVisitV2.inner (@basicMV) s B l ad hq hk (basic_exact _))
  obtain ⟨z',_,other,_,fr,out⟩ := run b.window b.fits_window v old
  obtain rfl : z=z' := uniqueMemory middle other
  have safe : Safe (childArea l (SlideVisitV2.innerTop s l)) (SlideShort.parked l) := by
    simp only [SlideShort.parked,fixedFields,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply (park_scalar ..).mpr; short_call_bounds l
  let inputs := childWords r l++SlideShort.parked l
  have retained : SlideMemory.Known inputs z := (known_append _ _ _).mpr
    ⟨out.1,transport safe fr ((known_append _ _ _).mp hv).2⟩
  obtain ⟨wk,peak⟩ := short_slide_ledger B large ad child fit
  have count : r.calls.length < w.hi := by
    have de := l.descEnd
    change l.desc+5*(r.calls.length+1) ≤ l.data at de
    have dat : l.data ≤ l.work := by short_layout l
    omega
  have rwds : ReportFits w 0 0 (report r l) := by
    refine ⟨by simpa [report] using wk,by simpa [report] using peak,?_,?_,Top.abBelow count,Nat.zero_le _⟩
    · apply Top.abBelow (x := l.rp); short_layout l
    · apply Top.abBelow (x := l.zp); short_layout l
  have lo : LowFits w low := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  have last := resumeP w false l.fp l.work 0 0 l.high (by short_layout l) (by omega) low (report r l) lo rwds
  obtain ⟨v',n,exit,_,_,_⟩ := last z (Journal.read (j := Journal.entry inputs) (fun _ hit => known_of_mem retained hit)
    (by slide_read_sources))
  exact ⟨v',i+(h+n),SlideLink.steps enterTexts _ (enter.seq (middle.seq exit))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
