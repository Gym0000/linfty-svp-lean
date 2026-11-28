import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAskFrame
import LinftySVP.Layered.Impl.ReduceBasis.TopFillCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

private theorem peakDiffP (w : Window) (pk fresh : ℕ) (high : 256 < w.hi)
    (wp : pk.size ≤ (w.env 0).width) (wf : fresh.size ≤ (w.env 0).width) :
    Top.PRule w (op (.sub 153 217 152)) {153}
      [reg 217 fresh,reg 152 pk] [scalar 153 ((fresh : ℤ)-pk)] 1 := by
  intro u h
  simp only [known_cons,known_nil,reg,scalar_holds,and_true] at h ⊢
  refine ⟨_,1,Steps.atom (.sub 153 217 152) (by simp [Named.Op.lower]) ?_,le_rfl,?_,?_⟩
  · simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,h.2]
    (repeat' apply And.intro) <;> first | exact wf | exact wp | omega
  · exact SameOutside.update_singleton _ _ _
  · simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2]

private theorem savePeakP (w : Window) (fp pk fresh : ℕ) (hf : 257 < fp) (frame : fp+13 < w.hi)
    (wp : pk.size ≤ (w.env 0).width) (wf : fresh.size ≤ (w.env 0).width) :
    Top.PRule w (.ifPos 153 (SlideWorkspace.put 13 MV.peak) .skip) (ledgerWrites fp)
      [reg 3 fp,reg 217 fresh,scalar 153 ((fresh : ℤ)-pk)] [] 4 := by
  intro u hu
  simp only [known_cons,known_nil,reg,scalar_holds,and_true] at hu
  have high : ctl < w.hi := by change 256 < w.hi; omega
  have tag : bits (u (153 : R).val) ≤ (w.env 0).width := by
    change bits (u 153) ≤ _; rw [hu.2.2]; exact Top.fillNatDiffBits wf wp
  by_cases good : pk < fresh
  · obtain ⟨v,k,st,le,fr,_⟩ := InstallWindow.storeWordP w fp 13 fresh 217 (by decide) hf frame wf u
      ⟨(scalar_holds ..).mpr hu.1,(scalar_holds ..).mpr hu.2.1,trivial⟩
    exact ⟨v,1+k,Steps.ifTrue (by change 0<u 153; omega) high tag st,by omega,
      fr.mono (by intro i hi; simp [ledgerWrites,SlideDescriptors.bank] at *; omega),trivial⟩
  · refine ⟨_,3,Steps.ifFalse (by change ¬0<u 153; omega) high tag (Steps.skip w u),by decide,?_,trivial⟩
    exact (SameOutside.refl _ u).update (by simp [ledgerWrites,SlideDescriptors.bank,show ctl=256 from rfl]) 1

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_reads); (· intro i h; simp [ledgerWrites,SlideDescriptors.bank] at *; omega)))
theorem collectP (w : Window) (fp old pk ops fresh : ℕ) (hf : 257 < fp) (loc : fp+13 < w.hi)
    (bill : (old+ops).size ≤ (w.env 0).width) (peak : (max pk fresh).size ≤ (w.env 0).width) :
    Top.PRule w (SlideWorkspace.collect 12 13) (ledgerWrites fp) (ledgerInputs fp old pk ops fresh)
      [field fp 12 (old+ops),field fp 13 (max pk fresh)] 15 := by
  have wo := (Nat.size_le_size (Nat.le_add_right old ops)).trans bill
  have wp := (Nat.size_le_size (le_max_left pk fresh)).trans peak
  have wf := (Nat.size_le_size (le_max_right pk fresh)).trans peak
  have run : Top.PRule w (SlideWorkspace.collect 12 13) (ledgerWrites fp) (ledgerInputs fp old pk ops fresh) []
      (3+(1+(3+(3+(1+(4+0)))))) := by
    apply Top.beginP
    apply Top.advanceP (InstallWindow.loadWordP w fp 12 old 152 hf (by omega) wo)
    · slide_read_sources
    · intro i h; simp [ledgerWrites,SlideDescriptors.bank] at *; omega
    adv (InstallWindow.addWordsP w 152 152 216 old ops (by omega) wo ((Nat.size_le_size (Nat.le_add_left ops old)).trans bill))
    adv (InstallWindow.storeWordP w fp 12 (old+ops) 152 (by decide) hf (by omega) bill)
    adv (InstallWindow.loadWordP w fp 13 pk 152 hf loc wp)
    adv (peakDiffP w pk fresh (by omega) wp wf)
    apply Top.advanceP (savePeakP w fp pk fresh hf loc wp wf)
    · glue_reads
    · exact fun _ h => h
    exact Top.finishP (by slide_read_sources)
  exact Top.fillResultP run (PhysicalRule.uniform (ledgerRule fp old pk ops fresh hf))

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
