import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAsk
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageFinish
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageExecution
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageNested

/-! Composition on the original parent page. The only provider premise of
the entire suffix is the physical reservation of its single final call. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideShort

theorem suffix_page (s : SlideOracleV2.Interface (@exactMV)) {a : Input} {A : RationalBasis a.n}
    (reach : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let r := C5.slide (@exactMV) B k
    ChildFits s a fp l.work (projected (@exactMV) B k) →
      Placements.RunsInPage a fp (suffixText s) (WithHistory l (live l low B r) r.calls) := by
  intro B k l r child w fit u hu
  obtain ⟨v,i,proj,_,hp⟩ := project_page reach j large fp high w fit u hu
  obtain ⟨z,n,ask,_,_,ha⟩ := final_ask_page reach j large fp high s child w fit v hp
  obtain ⟨out,h,tail,_,_,_⟩ := finish_page reach j large fp high w fit z ha
  exact ⟨out,i+(n+h),SlideLink.steps projectTexts _ (proj.seq (ask.seq tail))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
