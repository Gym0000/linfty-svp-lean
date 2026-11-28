import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishStages

/-! Composition on the physical journal written by the install meter. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Known)
open SlideInstall

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· install_reads); (· intro i hi; install_bounds)))
theorem finish_of_stages (w : Window) {m d} (args : SlidePort.Args m d) (fp : ℕ) (hf : 257 < fp)
    (lll : LLLStage w args fp) (embed : EmbedStage w args fp) (tidy : TidyStage w args fp) :
    ∃ fee, Top.PFrag w (seqs finishTexts) (region fp (ceiling (finishBase args fp) m d))
      (afterMeter args fp).At (Known (resultWords args fp)) fee := by
  let cp := SlidePort.scratchBase fp args .install
  let p := finishBase args fp
  obtain ⟨fb,bz,zo,oc⟩ := seedRoom args fp
  change SlidePort.outputBase fp m d+2*(d*d) ≤ cp at oc
  obtain ⟨cu,ux,xt,tl,le,ew⟩ := offsets cp m d
  change embedded cp m d+2*(d*d)=p at ew
  have top₁ : LLL.limit p m d ≤ ceiling p m d := le_max_left ..
  have top₂ : LLL.limit p m (d-1) ≤ ceiling p m d := (le_max_left ..).trans (le_max_right ..)
  have top₃ : LLL.limit p d d ≤ ceiling p m d := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨basisEnd,reduceEnd,changeEnd⟩ := SlideMemory.numericalRoom (finishBase args fp) m d
  dsimp only [p,cp] at oc cu ux xt tl le ew top₁ top₂ top₃
  obtain ⟨f,left⟩ := lll
  obtain ⟨g,middle⟩ := embed
  obtain ⟨h,right⟩ := tidy
  refine ⟨f+(g+(h+0)),?_⟩
  adv left
  adv middle
  adv right
  exact Top.finishP (by install_reads)

theorem finishSafety4_of_lll (inner : InstallLLL) : FinishSafety4 := by
  intro a A reach j fp hf w fit
  obtain ⟨_,rule⟩ := finish_of_stages w (roundArgs A j) fp hf
    (lll_reachable reach j fp hf w fit (inner a A reach j fp hf w fit))
    (embed_reachable reach j fp hf w fit) (tidy_reachable reach j fp hf w fit)
  exact (ofPFrag rule).safety

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
