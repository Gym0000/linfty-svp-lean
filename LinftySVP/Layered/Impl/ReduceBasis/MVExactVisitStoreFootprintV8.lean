import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitPrefixTransferV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallSourceV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitNumericalFuelV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallNativeV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallIndirectV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory

private theorem installQuiet : (fragment ctl (lowered SlideProgram.install) 0).all ShortBank.quiet=true := by
  decide +kernel

/-- Every indirect write already lies in the lent region, the frame-pointer register,
or one of the two read-only input planes. This conclusion concerns every prefix. -/
theorem visitStoreFootprint {m r} (l : SlidePlacedInstall.Layout m r) (a : SlidePort.Args m r)
    (dir wp cnt : ℕ) (u : Memory) (pre : Known (SlidePlacedInstall.inputs l a dir wp cnt) u) :
    AtSteps (fragment ctl (lowered SlideProgram.install) 0) (Executed.count SlideProgram.install u)
      (⟨0,u,false,0,0⟩ : State) (fun n i => ∀ ptr v, i=.store ptr v →
        (n ptr).toNat∈visitLentArea l ∨ (n ptr).toNat=3 ∨ (n ptr).toNat∈Finset.Ico l.bp (l.bp+2*(m*r)) ∨
          (n ptr).toNat∈Finset.Ico l.zp (l.zp+r)) := by
  classical
  intro j hj n reach live i fetch ptr val op
  let key := (n.mem ptr).toNat
  by_contra fail
  push_neg at fail
  obtain ⟨outside,reg3,bas,coef⟩ := fail
  change key∉visitLentArea l at outside
  have frame : key∉Finset.Ico l.fp (l.fp+80) := fun h =>
    outside (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have free (z : ℤ) : Known (SlidePlacedInstall.inputs l a dir wp cnt) (u.update key z) := by
    apply transport (D := {key}) _ (SameOutside.update_singleton u key z) pre
    intro s hs k
    simp only [SlidePlacedInstall.inputs,SlidePlacedInstall.fields,SlidePlacedInstall.inputFields,
      SlideFrame.memoryFields,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals have hk := k.isLt
    all_goals simp only [SlideMemory.basis,SlideMemory.scalar,field,reg,SlideMemory.coeff,Finset.mem_singleton,
      Finset.mem_Ico] at hk ⊢
    all_goals change ¬_ = key
    all_goals simp only [Finset.mem_Ico] at frame bas coef
    all_goals dsimp only [key] at *; omega
  have exclude := VisitAccess.store_excluded key pre free installQuiet (by
    obtain ⟨b,run⟩ := SlidePlacedInstall.paid l a dir wp cnt
    refine ⟨{b with steps := SlidePlacedInstall.fee l a},?_⟩
    intro n h
    obtain ⟨z,k,st,pay,fr,_⟩ := run b.window b.fits_window n h
    exact ⟨z,k,st,pay,fr key outside⟩)
  exact exclude j hj n reach live i fetch ptr val op rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
