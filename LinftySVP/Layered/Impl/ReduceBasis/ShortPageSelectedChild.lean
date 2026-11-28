import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveFinish
import LinftySVP.Layered.Impl.ReduceBasis.ShortPagePrimalInstallCall
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageDualPrimalCall
import LinftySVP.Layered.Impl.ReduceBasis.KernDualPage

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open private SlideVisitV2.childRunV2 from LinftySVP.Layered.Impl.ReduceBasis.SlideMoveBranchV2

namespace MoveSite
variable {c : TourRequest} (v : MoveSite c)
noncomputable abbrev operand := SlideVisitV2.operand v.block v.dual
noncomputable abbrev primalFrame := if v.dual then SlideDualMove.child v.layout.child else v.layout.child
theorem recordPrefix : SlideArena.Prefix (v.past++[SlideHistory.record (@exactMV) v.operand]) c.hist := by
  have h := v.hit
  rw [SlideHistory.moveAt_calls] at h; exact h

theorem primalRoom (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) : v.primalFrame.cp+96<w.hi := by
  let room := SlideArena.room c.layout v.past v.recordPrefix
  have rn := (Nat.le_add_left v.r v.i).trans (v.inside.trans (Nat.sub_le ..))
  have cap := cursor_room w fit (query_offset c.reach c.j c.large c.fp c.high v.past v.r v.dual rn room)
  have same : v.primalFrame.cp=queryBase c.layout v.past v.r v.dual room :=
    primalFrame_work c.layout v.past v.r v.dual room
  change queryBase c.layout v.past v.r v.dual room+100*(c.a.n+2)^2 ≤ w.hi at cap
  rw [same]
  have pad := Nat.pow_le_pow_left (show 2≤c.a.n+2 by omega) 2
  omega

theorem subWords (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    let r := SlideMove.subRun (@exactMV) v.block v.dual
    r.localOps.size ≤ (w.env 0).width ∧ r.peak.size ≤ (w.env 0).width := by
  intro r
  have ho := v.ops
  have hp := v.peak
  rw [SlideMove.model] at ho hp
  change _+r.localOps+_≤ c.run.localOps at ho
  change max (max _ r.peak) _≤ c.run.peak at hp
  obtain ⟨a,b⟩ := c.run_words w fit
  exact ⟨(Nat.size_le_size (by omega : r.localOps≤c.run.localOps)).trans a,
    (Nat.size_le_size (by omega : r.peak≤c.run.peak)).trans b⟩

theorem primalWords (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    let p := C5.primal (@exactMV) v.operand
    p.localOps.size ≤ (w.env 0).width ∧ p.peak.size ≤ (w.env 0).width := by
  have h := v.subWords w fit
  cases flag : v.dual with
  | false => simpa only [operand,SlideVisitV2.operand,SlideMove.subRun,flag,ite_false,Bool.false_eq_true] using h
  | true =>
    simp only [SlideMove.subRun,flag,ite_true] at h
    rw [SlideDualMove.model] at h
    simp only [operand,SlideVisitV2.operand,flag,ite_true]
    exact ⟨(Nat.size_le_size ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))).trans h.1,
      (Nat.size_le_size ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))).trans h.2⟩
end MoveSite

def PlacedInstallRuns : Prop :=
  ∀ (c : TourRequest) (v : MoveSite c), let l := v.primalFrame
    Placements.RunsInPage c.a c.fp SlideProgram.install (Known (SlidePlacedInstall.inputs l.child
      (SlidePrimal.childArgs (@exactMV) v.operand) (l.rp+5) (l.zp+v.r+2*(c.a.n*v.r)) (v.past.length+1)))

theorem primalAtSite {s : SlideOracleV2.Interface (@exactMV)} (provider : Placements.RelativeProvider₂ s) (install : PlacedInstallRuns)
    (c : TourRequest) (v : MoveSite c) (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    let h := SlideVisitV2.ceiling s c.hist
    let l := v.primalFrame
    let B := v.operand
    Top.PFrag w (SlidePrimalV2.text s.code) (SlideSingle.region l (SlideVisitV2.primalTop h l))
      (SlidePrimal.entry l B) (SlideSingle.returned l (C5.primal (@exactMV) B)) (SlidePrimal.fee (@exactMV) B l+SlideOracleV2.extra B) := by
  intro h l B
  have sizes := Placements.shortCallsFit₂_of_relative provider
    c.reach c.j c.large c.fp c.high
  obtain ⟨bill,peak⟩ := v.primalWords w fit
  obtain ⟨_,mw⟩ := c.page_geometry w fit
  have dh : v.r≤c.a.n := (Nat.le_add_left ..).trans (v.inside.trans (Nat.sub_le ..))
  apply recoverPaid (SlideVisitV2.primal (@exactMV) s B l (SlideVisitV2.atMove (c.providers s) c.B v.U v.dual v.hit))
  intro u hu
  obtain ⟨x,i,ask,_,_,post⟩ := (nested_ask_page c.reach c.j c.large c.fp c.high sizes.nested v.past B v.dual v.recordPrefix w fit) u hu
  obtain ⟨z,j,call,_,_,_⟩ := (primalInstallCallP w (@exactMV) s B l (v.primalRoom w fit) (by omega) (by omega) bill peak (install c v w fit)) x post
  exact ⟨z,i+(j+0),SlideLink.steps [SlideCalls.enterNested,SlideAskV2.ask s 0 1 2 18] _
    (ask.seq (call.seq (Steps.skip w z)))⟩

theorem chosenAtSite {s : SlideOracleV2.Interface (@exactMV)} (provider : Placements.RelativeProvider₂ s) (install : PlacedInstallRuns)
    (c : TourRequest) (v : MoveSite c) (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    let h := SlideVisitV2.ceiling s c.hist
    let l := v.layout
    let M := v.block
    Top.PFrag w (SlideVisitV2.chosenCode s.code v.dual) (SlideSingle.region l.child (SlideVisitV2.chosenTop h l v.dual))
      (SlidePrimal.entry l.child M) (SlideSingle.returned l.child (SlideMove.subRun (@exactMV) M v.dual))
      (SlideVisitV2.chosenFee (@exactMV) l M v.dual) := by
  intro h l M
  apply recoverPaid (SlideVisitV2.childRunV2 (@exactMV) s (hi := h) l M v.dual (SlideVisitV2.atMove (c.providers s) c.B v.U v.dual v.hit))
  have sub := primalAtSite provider install c v w fit
  cases flag : v.dual with
  | false =>
    simp only [MoveSite.primalFrame,MoveSite.operand,SlideVisitV2.operand,flag,Bool.false_eq_true,ite_false] at sub
    exact (InstallWindow.ofPFrag sub).safety
  | true =>
    let child := l.child
    simp only [MoveSite.primalFrame,MoveSite.operand,SlideVisitV2.operand,flag,ite_true] at sub
    have log := nested_query_mem v.recordPrefix
    simp only [MoveSite.operand,SlideVisitV2.operand,flag,ite_true] at log
    have visits := v.subWords w fit
    simp only [SlideMove.subRun,flag,ite_true] at visits
    have parts := KernDual.pageRules c.reach c.j c.large c.fp c.high v.past v.i v.r (by have := v.two; omega)
      v.inside v.U v.state log (SlideArena.moveRoom (@exactMV) c.B v.U c.layout v.past v.i v.r v.dual v.hit)
      w fit visits.1 visits.2
    have eq : child=(SlideArena.moveLayout c.layout v.past v.r true
        (SlideArena.moveRoom (@exactMV) c.B v.U c.layout v.past v.i v.r v.dual v.hit)).child := by
      dsimp only [child,l,MoveSite.layout]; simp only [flag]
    change KernDual.PageRules w _ M at parts
    rw [←eq] at parts
    have room := v.primalRoom w fit
    simp only [MoveSite.primalFrame,flag,ite_true] at room
    obtain ⟨_,mw⟩ := c.page_geometry w fit
    have rh : v.r≤c.a.n := (Nat.le_add_left ..).trans (v.inside.trans (Nat.sub_le ..))
    have call := dualPrimalCallP w (@exactMV) s (hi := h) M child (by
      change SlideDualMove.work l.child+96+96<w.hi at room
      exact (Nat.le_add_right (SlideDualMove.work l.child+96) 96).trans_lt room)
      (show c.a.n<w.hi by omega) (rh.trans_lt (by omega)) visits.1 visits.2 sub
    intro u hu
    obtain ⟨x,i,openFrame,_,_,ready⟩ := parts.1 u hu
    obtain ⟨y,j,pre,_,_,args⟩ := parts.2.1 x ready
    obtain ⟨z,k,mid,_,_,res⟩ := call y args
    obtain ⟨v',n,last,_,_,_⟩ := parts.2.2 z res
    exact ⟨v',i+(j+(k+n)),SlideLink.steps (SlideCalls.enterNested::SlideDualMove.allocs.map SlideFrame.Action.text) _
      (openFrame.seq (SlideLink.steps SlideDualMove.beforeTexts _ (pre.seq (mid.seq last))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
