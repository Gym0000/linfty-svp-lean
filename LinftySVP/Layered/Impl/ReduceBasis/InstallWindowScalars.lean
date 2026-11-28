import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowSupport

/-! Frame data may exceed the address bound. Only its binary width is
required; effective addresses keep their independent window bound. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Known reg field)

theorem loadWordP (w : Window) (fp slot n : ℕ) (r : R) (hp : 257 < fp)
    (loc : fp+slot < w.hi) (wide : n.size ≤ (w.env 0).width) :
    Top.PRule w (SlideWorkspace.get slot r) {155,r.val} [reg 3 fp,field fp slot n] [reg r.val n] 3 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds] at h
  obtain ⟨ptr,val⟩ := h
  have addr : ((fp : ℤ)+slot).toNat=fp+slot := by omega
  have ne : fp+slot≠155 := by omega
  refine ⟨evalBlock (SlideWorkspace.getOps slot r) u,3,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,SlideWorkspace.getOps,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      Op.eval,Finsupp.update_apply,ptr,val,addr,ne]
    (repeat' apply And.intro) <;> first | exact wide | window_close
  · exact evalBlock_frame (by simp [SlideWorkspace.getOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,SlideWorkspace.getOps,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,ptr,val,addr,ne]

theorem storeWordP (w : Window) (fp slot n : ℕ) (r : R) (nr : r.val≠155) (hp : 257 < fp)
    (loc : fp+slot < w.hi) (wide : n.size ≤ (w.env 0).width) :
    Top.PRule w (SlideWorkspace.put slot r) {155,fp+slot} [reg 3 fp,reg r.val n] [field fp slot n] 3 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨ptr,val⟩ := h
  have addr : ((fp : ℤ)+slot).toNat=fp+slot := by omega
  refine ⟨evalBlock (SlideWorkspace.putOps slot r) u,3,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,SlideWorkspace.putOps,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      Op.eval,Finsupp.update_apply,ptr,val,addr,nr]
    (repeat' apply And.intro) <;> first | exact wide | window_close
  · exact evalBlock_frame (by simp [SlideWorkspace.putOps,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,
      Finsupp.update_apply,ptr,addr])
  · simp [SlideMemory.known_cons,field,SlideMemory.scalar_holds,SlideWorkspace.putOps,evalBlock,Named.Op.lower,
      bank,Op.eval,Finsupp.update_apply,ptr,val,nr,addr]

theorem addWordsP (w : Window) (dst a b : R) (x y : ℕ) (high : 256 < w.hi)
    (wx : x.size ≤ (w.env 0).width) (wy : y.size ≤ (w.env 0).width) :
    Top.PRule w (op (.add dst a b)) {dst.val} [reg a.val x,reg b.val y] [reg dst.val (x+y)] 1 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  refine ⟨_,1,Steps.atom (.add dst a b) (by simp [Named.Op.lower]) ?_,le_rfl,?_,?_⟩
  · simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,h.2]
    (repeat' apply And.intro) <;> first | exact wx | exact wy | omega
  · simpa [Named.Op.lower,bank,Op.eval] using SameOutside.update_singleton u dst.val (u a.val+u b.val)
  · simp [SlideMemory.known_cons,reg,SlideMemory.scalar_holds,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2]

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_reads); (· glue_writes)))
theorem addFieldWordsP (w : Window) (fp dst a b x y : ℕ) (hp : 257 < fp)
    (sa : fp+a < w.hi) (sb : fp+b < w.hi) (sd : fp+dst < w.hi)
    (wide : (x+y).size ≤ (w.env 0).width) :
    Top.PRule w (SlideWorkspace.addSlot dst a b) {152,153,155,fp+dst}
      [reg 3 fp,field fp a x,field fp b y] [field fp dst (x+y)] 10 := by
  have wx := (Nat.size_le_size (Nat.le_add_right x y)).trans wide
  have wy := (Nat.size_le_size (Nat.le_add_left y x)).trans wide
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(1+(3+0)))) ?_ (by omega)
  adv (loadWordP w fp a x 152 hp sa wx)
  adv (loadWordP w fp b y 153 hp sb wy)
  adv (addWordsP w 152 152 153 x y (by omega) wx wy)
  adv (storeWordP w fp dst (x+y) 152 (by decide) hp sd wide)
  exact Top.finishP (by glue_reads)

theorem constantsP (w : Window) (high : 256 < w.hi) :
    Top.PRule w MV.constants {44,45,46} [] [reg 44 0,reg 45 1,reg 46 2] 3 := by
  intro u _
  refine ⟨evalBlock [.const 44 0,.const 45 1,.const 46 2] u,3,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]
    window_close
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,SlideMemory.scalar_holds,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
