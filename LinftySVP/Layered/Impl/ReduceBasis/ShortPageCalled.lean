import LinftySVP.Layered.Impl.ReduceBasis.ShortPageEnter
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageResume
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSuffix

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlideShort

theorem called_of_slide_page (s : SlideOracleV2.Interface (@exactMV)) {a : Input} {A : RationalBasis a.n}
    (reach : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257<fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    Placements.RunsInPage a fp (SlideSelectedV2.slideText s.code) (SlideMemory.Known (childInputs l B)) →
      Placements.RunsInPage a fp (SlideSelectedV2.called s) (SlideMemory.Known (openingOut l B)) := by
  intro B k l body w fit u hu
  let r := C5.slide (@exactMV) B k
  let q := C5.query (@exactMV) (projected (@exactMV) B k)
  have top := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at top
  have room : l.work+96<w.hi := by
    have h := Nat.one_le_pow 2 (a.n+2) (by omega)
    omega
  have dim : a.n<w.hi := by nlinarith
  have kn : k ≤ a.n-j.val := (block_range large).2.2
  obtain ⟨v,i,enter,_,_,hv⟩ := enterSlideP w l B room dim (by omega) (show k<w.hi by omega) u hu
  have old := ((known_append _ _ _).mp hv).1
  obtain ⟨z,h,middle⟩ := body w fit v old
  obtain ⟨hq,hk,_⟩ := block_range large
  let ceiling := SlideVisitV2.innerTop s l
  obtain ⟨b,run⟩ := (uniformPaid (SlideVisitV2.inner (@exactMV) s B l (SlideOracleV2.round_suffix A reach.1.1 j) hq hk (mv_exact _)))
  obtain ⟨z',_,other,_,fr,out⟩ := run b.window b.fits_window v old
  obtain rfl : z=z' := uniqueMemory middle other
  have safe : Safe (childArea l ceiling) (SlideShort.parked l) := by
    simp only [SlideShort.parked,fixedFields,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply (park_scalar ..).mpr; short_call_bounds l
  let inputs := childWords r l++SlideShort.parked l
  have retained : SlideMemory.Known inputs z := (known_append _ _ _).mpr
    ⟨out.1,transport safe fr ((known_append _ _ _).mp hv).2⟩
  have sW := std_in_page fit
  obtain ⟨sum,pk⟩ := suffix_ledger reach j large
  have wk : r.localOps.size ≤ (w.env 0).width := (Nat.size_le_size
    (show r.localOps ≤ r.localOps+q.localOps+arithmeticFee (measure (@exactMV) B k) by omega)).trans (sum.trans sW)
  have peak := (Nat.size_le_size (le_max_left r.peak q.peak)).trans (pk.trans sW)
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
  have last := resumeP w false l.fp l.work 0 0 l.high (by short_layout l) room low (report r l) lo rwds
  obtain ⟨v',n,exit,_,_,_⟩ := last z (Journal.read (j := Journal.entry inputs) (fun _ hit => known_of_mem retained hit)
    (by slide_read_sources))
  exact ⟨v',i+(h+n),SlideLink.steps enterTexts _ (enter.seq (middle.seq exit))⟩

/-- What remains of the inner conjunction after the 79-step enter and
63-step resume have both been paid and checked on the parent page. -/
def SlideBodyResources (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A →
    ∀ (j : Fin a.n), 64 ≤ a.n-j.val → ∀ fp : ℕ, ∀ high : 257<fp,
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    (∀ q : Query, q ∈ (shortVia (@exactMV) B k).calls → ∀ p : ℕ, 257 < p → SlideTopV2.RelativeCall s a p q.basis) →
    Placements.RunsInPage a fp (SlideSelectedV2.slideText s.code) (SlideMemory.Known (childInputs l B))

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
