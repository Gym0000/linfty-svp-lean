import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowPrefix
import LinftySVP.Layered.Impl.ReduceBasis.KernCopy
import LinftySVP.Layered.Proofs.C5.WidthsExplicitWords

/-! Completion multiplication and projection execute in the original
install window. Matrix data and rational intermediates use separate bounds. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Known reg field Buffer)
open SlideInstall

theorem geometry {m d} (a : Input) (fp : ℕ) (B : Mat m d) (z : Coeff d)
    (hp : 257 < fp) (hm : m ≤ a.n) (hd : d ≤ a.n) (w : Window)
    (fit : (Top.installBudget4 a fp B z).fits w) :
    fp+96 < w.hi ∧ m < w.hi ∧ d < w.hi ∧
      bufferStart (SlidePort.scratchBase fp (Top.installArgs B z) .install) m d < w.hi ∧
      SlideInstall.top (Top.installArgs B z) fp < w.hi := by
  have pageRoom := SlideInstall.page_room a.n a.S
  have hi : fp+page a.n a.S ≤ w.hi := fit.1
  have dim : a.n < page a.n a.S := by nlinarith
  have bound := (top_lt_page a fp (Top.installArgs B z) hm hd).trans_le hi
  have below : bufferStart (SlidePort.scratchBase fp (Top.installArgs B z) .install) m d  ≤ 
      SlideInstall.top (Top.installArgs B z) fp := by
    apply le_trans _ (le_max_left ..)
    simp only [LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,SizePass.baseR,
      SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]
    omega
  exact ⟨by nlinarith,by omega,by omega,below.trans_lt bound,bound⟩

theorem project {m d} (w : Window) (args : SlidePort.Args m d) (fp : ℕ) (hp : 257 < fp)
    (positive : 0 < d) (mHi : m < w.hi) (dHi : d < w.hi) (cap : SlideInstall.top args fp < w.hi)
    (WA WG : ℕ) (wB : ∀ i j, Rational.Width (args.basis i j) WA)
    (wU : ∀ i j, Rational.Width (C5.completion args.coeff i j : ℚ) WA)
    (wa : WA ≤ (w.env 0).width) (dot : 1+d*(2*WA+1) ≤ (w.env 0).width)
    (wA : ∀ i j, Rational.Width (shifted args i j) (w.env 0).width)
    (wd : Kern.Widths m WG (w.env 0).width) (gs : Kern.GramWidth (shifted args) WG) :
    ∃ fee, Top.PRule w (seqs projectionTexts) (projectionArea args fp hp)
      (active args fp) (projected args fp) fee := by
  let sp := SlidePort.scratchBase fp args .install
  let p := bufferStart sp m d
  let l := multiplicationRoom args fp hp
  obtain ⟨fb,bz,zo,oc⟩ := seedRoom args fp
  obtain ⟨cu,ux,xt,tl,le,ew⟩ := offsets sp m d
  change SlidePort.outputBase fp m d+2*(d*d) ≤ sp at oc
  have source : Buffer fp p (changedBasis sp d) (2*(m*d)) :=
    ⟨⟨by omega,Or.inr (by change fp+96 ≤ _; omega)⟩,by dsimp only [p]; omega⟩
  have dest : Buffer fp p (projectedBasis sp m d) (2*(m*(d-1))) :=
    ⟨⟨by omega,Or.inr (by change fp+96 ≤ _; omega)⟩,by dsimp only [p]; omega⟩
  have lllHi : LLL.limit p m d < w.hi := (le_max_left ..).trans_lt cap
  have blockHi : SlideBlock.limit p m d (d-1) < w.hi :=
    ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))).trans_lt cap
  have twice : 2*(d-1) ≤ w.hi := by
    have h := lllHi
    simp only [LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase] at h
    omega
  eapply Exists.intro
  apply Top.beginP
  apply Top.advanceP (Kern.applyFramePublic w l 2 20 21 (by decide) (by decide) (by decide)
    args.basis (C5.completion args.coeff) WA positive wB wU wa dot wA lllHi mHi dHi)
  · slide_read_sources
  · exact Finset.subset_union_left
  apply Top.advanceP (Kern.blockFrameGram w (shifted args) fp p (changedBasis sp d) (projectedBasis sp m d)
    21 41 18 22 1 (d-1) WG hp (by (dsimp only [p]; omega)) source dest (by decide) (by decide) (by decide) (by decide) wd gs
    blockHi (by omega) twice mHi dHi)
  · slide_read_sources
    all_goals apply (SlideMemory.park_scalar ..).mpr
    all_goals change _∉SlideMemory.applyArea (multiplicationRoom args fp hp)
    all_goals simp only [SlideMemory.applyArea,multiplicationRoom,SlideDescriptors.bank,Finset.mem_union,
      Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]
    all_goals dsimp only [sp] at *; omega
  · exact Finset.subset_union_right
  apply Top.finishP
  slide_read_sources
  all_goals first
    | apply (SlideMemory.park_scalar ..).mpr
    | (apply SlideMemory.park_plane; intro _ _ _)
    | (apply SlideMemory.parkCoeff; intro _ _ _)
  all_goals simp only [SlideMemory.blockArea,SlideMemory.applyArea,multiplicationRoom,l,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at *
  all_goals dsimp only [sp,p] at *; omega

theorem project_reachable {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (fp : ℕ) (hp : 257 < fp) (w : Window)
    (fit : (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w) :
    let args := Top.installArgs (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out
    Runs w (seqs projectionTexts) (Known (active args fp)) (Known (projected args fp)) := by
  intro args
  let M := Top.roundBlock A j
  have hd := (Nat.sub_le a.n j.val).trans (Widths.dimension a)
  have ws := Widths.install_matrices reach j
  have wfit := std_fit fit
  have boundB : width M  ≤  (Widths.scale a)^518 :=
    (Widths.projected_power reach j).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have small : (Widths.scale a)^518 ≤ stdWidth a := Widths.std le_rfl (by decide)
  have dot := (Widths.std (Widths.dot_power (Widths.two a) hd (le_refl ((Widths.scale a)^518))) (by decide)).trans wfit
  have geom := geometry a fp M (selectCoeff M).out hp le_rfl (Nat.sub_le ..) w fit
  have sw := (Widths.install_kernels_std reach j).1.operands
  have wd : Kern.Widths a.n (SlideSizeBounds.dataWidth (shifted args)) (w.env 0).width :=
    ⟨sw.one,sw.le.trans wfit,sw.bin.trans wfit,sw.dot.trans wfit,sw.rnd.trans wfit⟩
  have gs := (SlideSizeBounds.sizeOperands (shifted args) (Widths.completed_rank M (Widths.projected_rank reach j)) 1).gram
  obtain ⟨fee,rule⟩ := project w args fp hp (by omega) geom.2.1 geom.2.2.1 geom.2.2.2.2
    ((Widths.scale a)^518) (SlideSizeBounds.dataWidth (shifted args))
    (Widths.entry_of_width M boundB)
    (Widths.entry_of_width _ ws.completion) (small.trans wfit) dot
    (fun i j => Kern.width_mono (Widths.entry_of_width _ (Widths.std ws.completed (by decide)) i j) wfit) wd gs
  exact ofPFrag rule

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
