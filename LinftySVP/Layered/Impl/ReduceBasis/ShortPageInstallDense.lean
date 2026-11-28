import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInstallMath
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowTransfer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open SlidePlacedInstall
open SlideInstall (fullChange bufferStart)

private theorem placedPlanP {m d} (w : Window) (l : SlidePlacedInstall.Layout m d) (rp wp cnt : ℕ)
    (top : l.work<w.hi) (mh : m<w.hi) (dh : d<w.hi) :
    Top.PRule w plan.text (SlideDescriptors.bank ∪ Finset.Ico l.fp (l.fp+80))
      (fields l (inputFields l rp wp cnt)) (activeWords l rp wp cnt) 195 := by
  apply recoverPaid (planPaid l rp wp cnt)
  let h := SlideInstall.initialFields m d l.zp l.base
  intro u hu
  let xs := [(11,l.base),(4,l.zp),(1,d),(0,m)]
  have arg : Known [field l.fp 11 l.base,field l.fp 4 l.zp,field l.fp 1 d,field l.fp 0 m] u := by
    change Known [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,field l.fp 4 l.zp,field l.fp 10 l.dst,
      field l.fp 11 l.base,field l.fp 14 rp,field l.fp 15 wp,field l.fp 16 cnt] u at hu
    apply Journal.read (j := Journal.entry _) (fun _ mem => known_of_mem hu mem); slide_read_sources
  let run := InstallWindow.action w l.fp l.high plan h (SlideInstall.allocationReady (h := h) m d l.base rfl rfl rfl)
    (InstallWindow.allocation_fit (by placed_install_bounds l) mh dh (by placed_install_bounds l) top)
  exact run.safety u ⟨(scalar_holds ..).mp hu.1,l.high,SlideFrame.readTable xs arg⟩

private theorem placedCompactP {m d} (w : Window) (l : SlidePlacedInstall.Layout m d) (z : Coeff d) (rp wp cnt : ℕ)
    (top : l.work<w.hi) (dh : d<w.hi) (width : Completion.requiredWidth d (Completion.magnitude z) ≤ (w.env 0).width) :
    Top.PFrag w (seqs (compactPrepTexts++[Completion.code])) (compactArea l) (Known (activeWords l rp wp cnt++[coeff l.zp z]))
      (fun v => Columns.Stored v l.base (C5.completion z)) (9+Completion.stepBound d (Completion.magnitude z).size) := by
  apply recoverPaid (compact l z rp wp cnt)
  intro u hu
  have go := InstallWindow.loadsP w l.fp d l.zp l.base l.high (by placed_install_bounds l) dh
    (by placed_install_bounds l) (by placed_install_bounds l)
  obtain ⟨v,i,load,_,fr,regs⟩ := go u (Journal.read (j := Journal.entry _) (fun _ h => known_of_mem hu h) (by slide_read_sources))
  have data : (coeff l.zp z).Holds v := by
    intro k
    exact (fr (l.zp+k.val) (by have hi := l.coeffHigh; simp; omega)).trans ((((known_append _ _ u).mp hu).2.1) k)
  let lay : Completion.Layout w d := ⟨l.zp,l.base,l.coeffHigh,by placed_install_bounds l,by placed_install_bounds l⟩
  obtain ⟨out,n,run,_,_,_,_⟩ := Completion.run lay z ⟨(scalar_holds ..).mp regs.1,(scalar_holds ..).mp regs.2.1,
    (scalar_holds ..).mp regs.2.2.1,data⟩ width
  exact ⟨out,i+(n+0),SlideLink.steps compactPrepTexts _ (load.seq (run.seq (Steps.skip _ _)))⟩

theorem placedDenseP {m d} (w : Window) (l : SlidePlacedInstall.Layout m d) (a : SlidePort.Args m d) (rp wp cnt : ℕ)
    (top : l.work<w.hi) (mh : m<w.hi) (dh : d<w.hi)
    (width : Completion.requiredWidth d (Completion.magnitude a.coeff) ≤ (w.env 0).width)
    (entries : ∀ i j, bits (C5.completion a.coeff i j) ≤ (w.env 0).width) :
    Top.PRule w (seqs SlideInstall.denseTexts) (workArea l l.work)
      (inputs l a rp wp cnt) (dense l a rp wp cnt) (SlideInstall.denseFee a.coeff) := by
  apply recoverPaid (start l a rp wp cnt)
  intro u hu
  let active := SlidePlacedInstall.active l a rp wp cnt
  obtain ⟨v,i,alloc,_,fr,out⟩ := placedPlanP w l rp wp cnt top mh dh u (((known_append _ _ u).mp hu).1)
  have live : Known active v := by
    refine (known_append _ _ _).mpr ⟨out,transport ?_ fr (((known_append _ _ u).mp hu).2)⟩
    simp only [safe_cons,safe_nil,and_true]
    constructor
    · apply park_plane; intro _ _ _; placed_install_bounds l
    · apply parkCoeff; intro _ _ _; placed_install_bounds l
  obtain ⟨z,j,comp,_,frame,cols⟩ := placedCompactP w l a.coeff rp wp cnt top dh width v
    (Journal.read (j := Journal.entry active) (fun _ hit => known_of_mem live hit) (by slide_read_sources))
  have rd : Known [reg 3 l.fp,field l.fp 1 d,field l.fp 19 l.base,field l.fp 20 (fullChange l.base d)] z := by
    apply transport _ frame (Journal.read (j := Journal.entry active) (fun _ hit => known_of_mem live hit) (by slide_read_sources))
    simp only [safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply (park_scalar ..).mpr
    all_goals simp only [compactArea,Finset.mem_union,Finset.mem_Ico,SlideDescriptors.bank]; placed_install_bounds l
  have transfer := InstallWindow.compactFrame w (C5.completion a.coeff) l.fp l.base (fullChange l.base d)
    l.high (by placed_install_bounds l) (by placed_install_bounds l) (by placed_install_bounds l) le_rfl dh
    (by placed_install_bounds l) (by placed_install_bounds l) (by placed_install_bounds l) entries
  simp only [known_cons,known_nil,and_true,reg,field,scalar_holds] at rd
  obtain ⟨v',k,put,_⟩ := transfer z ⟨⟨rd.1,rd.2.1,rd.2.1,rd.2.2.1⟩,rd.2.2.2,SlideTransfer.compactData _ _ _ cols⟩
  exact ⟨v',i+(j+(k+0)),SlideLink.steps (SlideInstall.allocations.map SlideFrame.Action.text) _
    (alloc.seq (SlideLink.steps (compactPrepTexts++[Completion.code]) _ (comp.seq (put.seq (Steps.skip _ _)))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
