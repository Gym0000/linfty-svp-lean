import LinftySVP.Layered.Impl.ReduceBasis.SlidePlacedInstallLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideInstall (fullChange)
open FasterSVP.GDD26 (intMatrixRat)

def inputs {m d} (l : Layout m d) (a : SlidePort.Args m d) (rp wp cnt : ℕ) :=
  fields l (inputFields l rp wp cnt)++[basis l.bp a.basis,coeff l.zp a.coeff]
def active {m d} (l : Layout m d) (a : SlidePort.Args m d) (rp wp cnt : ℕ) :=
  activeWords l rp wp cnt++[basis l.bp a.basis,coeff l.zp a.coeff]
def dense {m d} (l : Layout m d) (a : SlidePort.Args m d) (rp wp cnt : ℕ) :=
  change (fullChange l.base d) (C5.completion a.coeff)::active l a rp wp cnt

theorem start {m d} (l : Layout m d) (a : SlidePort.Args m d) (rp wp cnt : ℕ) :
    PaidRule (seqs SlideInstall.denseTexts) (workArea l l.work)
      (inputs l a rp wp cnt) (dense l a rp wp cnt) (SlideInstall.denseFee a.coeff) := by
  let cp := l.base
  let up := fullChange cp d
  let E := workArea l l.work
  let U := C5.completion a.coeff
  let active := active l a rp wp cnt
  let Z := [basis l.bp a.basis,coeff l.zp a.coeff]
  let compacted (u : Memory) := SlideMemory.Known active u ∧ Columns.Stored u cp U
  have alloc : PaidRule plan.text E (inputs l a rp wp cnt) active 195 := by
    apply SlideInstall.keepPaid (planPaid l rp wp cnt) (by intro j h; dsimp only [E]; placed_install_bounds l)
      (fun u h => ((known_append _ _ u).mp h).1)
    intro u v h fr out
    refine (known_append _ _ _).mpr ⟨out,transport ?_ fr ((known_append _ _ _).mp h).2⟩
    simp only [safe_cons,safe_nil,and_true]
    constructor
    · apply park_plane; intro _ _ _; placed_install_bounds l
    · apply parkCoeff; intro _ _ _; placed_install_bounds l
  have comp : Paid (seqs (compactPrepTexts++[Completion.code])) E (SlideMemory.Known active) compacted
      (9+Completion.stepBound d (Completion.magnitude a.coeff).size) := by
    apply SlideInstall.keepPaid (compact l a.coeff rp wp cnt) (by intro j hi; dsimp [E,compactArea] at *; placed_install_bounds l)
    · intro u h
      apply Journal.read (j := Journal.entry active) (fun _ hit => known_of_mem h hit)
      slide_read_sources
    · intro u v h fr out
      refine ⟨transport ?_ fr h,out⟩
      simp only [active,SlidePlacedInstall.active,activeWords,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _) | (apply parkCoeff; intro _ _ _)
      all_goals simp only [compactArea,Finset.mem_union,Finset.mem_Ico,SlideDescriptors.bank]; placed_install_bounds l
  have trans := SlideTransfer.frame (intMatrixRat U) true l.fp 1 1 19 20 cp up l.high
    (by dsimp [cp]; placed_install_bounds l) (by dsimp [cp,up]; placed_install_bounds l)
    (Or.inl (by simp [up,cp,SlideTransfer.pitch,fullChange]))
  have pair : Paid (SlideMatrices.transfer true 1 1 19 20) E compacted
      (SlideMemory.Known (dense l a rp wp cnt)) (SlideTransfer.frameFee true d d) := by
    apply SlideInstall.keepPaid trans (by intro j hi; dsimp only [E,SlideFrameCopy.external,up,cp] at *; placed_install_bounds l)
    · intro u h
      have rd : SlideMemory.Known [reg 3 l.fp,field l.fp 1 d,field l.fp 19 cp,field l.fp 20 up] u := by
        apply Journal.read (j := Journal.entry active) (fun _ hit => known_of_mem h.1 hit)
        slide_read_sources
      simp only [known_cons,known_nil,and_true,reg,field,scalar_holds] at rd
      exact ⟨⟨rd.1,rd.2.1,rd.2.1,rd.2.2.1⟩,rd.2.2.2,SlideTransfer.compactData U cp u h.2⟩
    · intro u v h fr out
      have result : (change up U).Holds v := SlideWire.fromPairs _ _ _ (fun i j => out j i)
      refine ⟨result,transport ?_ fr h.1⟩
      simp only [active,SlidePlacedInstall.active,activeWords,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _) | (apply parkCoeff; intro _ _ _)
      all_goals simp only [SlideFrameCopy.external,up,cp,Finset.mem_union,Finset.mem_Ico]; placed_install_bounds l
  let last := pair.seq (SlideStraightCost.paid (SlideSwitch.skip E (SlideMemory.Known (dense l a rp wp cnt))) rfl)
  have mid := SlideLink.paid (compactPrepTexts++[Completion.code]) _ comp last
  have all := SlideLink.paid (SlideInstall.allocations.map SlideFrame.Action.text) _ alloc mid
  apply all.widen (fun _ h => h) (fun _ h => h)
  have fixed : SlideInstall.setupFee=204 := by decide
  simp only [SlideInstall.denseFee,SlideInstall.prefixFee,fixed]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
