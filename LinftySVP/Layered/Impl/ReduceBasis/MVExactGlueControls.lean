import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueInit
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCollect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private ShortPage.peakDiffP from LinftySVP.Layered.Impl.ReduceBasis.ShortPageCollect
open private countTest chooseLeft from LinftySVP.Layered.Impl.ReduceBasis.MVExactDescendingV4
private theorem glueSavePeak (w : Window) (fp pk fresh : ℕ) (hf : 257 < fp) (frame : fp+13 < w.hi)
    (wp : pk.size ≤ (w.env 0).width) (wf : fresh.size ≤ (w.env 0).width) :
    Top.PRule w (.ifPos 153 (writeParent 13 MV.peak) .skip) (collectWrites fp)
      [reg 14 fp,reg 217 fresh,scalar 153 ((fresh : ℤ)-pk)] [] 4 := by
  intro u hu
  simp only [known_cons,known_nil,reg,scalar_holds,and_true] at hu
  have high : ctl < w.hi := by change 256 < w.hi; omega
  have tag : bits (u (153 : R).val) ≤ (w.env 0).width := by
    change bits (u 153) ≤ _; rw [hu.2.2]; exact Top.fillNatDiffBits wf wp
  by_cases good : pk < fresh
  · obtain ⟨v,k,st,le,fr,_⟩ := write_parent_in w fp 13 fresh 217 (by decide) hf frame wf u
      ⟨(scalar_holds ..).mpr hu.1,(scalar_holds ..).mpr hu.2.1,trivial⟩
    exact ⟨v,1+k,Steps.ifTrue (by change 0<u 153; omega) high tag st,by omega,
      fr.mono (by intro i hi; simp [collectWrites,show ctl=256 from rfl] at *; omega),trivial⟩
  · refine ⟨_,3,Steps.ifFalse (by change ¬0<u 153; omega) high tag (Steps.skip w u),by decide,?_,trivial⟩
    exact (SameOutside.refl _ u).update (by simp [collectWrites,show ctl=256 from rfl]) 1

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_read_fields); (· intro i h; simp [collectWrites] at *; omega)))
theorem glueCollect (w : Window) (fp old pk ops fresh : ℕ) (hf : 257 < fp) (loc : fp+13 < w.hi)
    (bill : (old+ops).size ≤ (w.env 0).width) (peak : (max pk fresh).size ≤ (w.env 0).width) :
    Top.PRule w (code (SlideWorkspace.collect 12 13)) (collectWrites fp) [reg 14 fp,field fp 12 old,field fp 13 pk,reg 216 ops,reg 217 fresh]
      [field fp 12 (old+ops),field fp 13 (max pk fresh)] 15 := by
  have wo := (Nat.size_le_size (Nat.le_add_right old ops)).trans bill
  have wp := (Nat.size_le_size (le_max_left pk fresh)).trans peak
  have wf := (Nat.size_le_size (le_max_right pk fresh)).trans peak
  have run : Top.PRule w (code (SlideWorkspace.collect 12 13)) (collectWrites fp) [reg 14 fp,field fp 12 old,field fp 13 pk,reg 216 ops,reg 217 fresh] []
      (3+(1+(3+(3+(1+(4+0)))))) := by
    apply Top.beginP
    apply Top.advanceP (read_parent_in w fp 12 old 152 hf (by omega) wo)
    · slide_read_sources
    · intro i h; simp [collectWrites] at *; omega
    adv₂ (InstallWindow.addWordsP w 152 152 216 old ops (by omega) wo ((Nat.size_le_size (Nat.le_add_left ops old)).trans bill))
    adv₂ (write_parent_in w fp 12 (old+ops) 152 (by decide) hf (by omega) bill)
    adv₂ (read_parent_in w fp 13 pk 152 hf loc wp)
    adv₂ (ShortPage.peakDiffP w pk fresh (by omega) wp wf)
    apply Top.advanceP (glueSavePeak w fp pk fresh hf loc wp wf)
    · glue_read_fields
    · exact fun _ h => h
    exact Top.finishP (by slide_read_sources)
  apply ShortPage.recoverPaid (SlideStraightCost.paid (collect_uniform fp old pk ops fresh hf) rfl)
  intro u h
  obtain ⟨v,k,st,_⟩ := run u h
  exact ⟨v,k,st⟩

private theorem countTestIn (w : Window) (d : ℕ) (cap : d<w.hi) (regs : 256<w.hi) :
    Top.PRule w (op (.sub 154 152 153)) {154} [reg 152 d,reg 153 d] [scalar 154 ((d:ℤ)-d)] 1 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (countTest d d) rfl)
  intro u h
  refine ⟨_,1,Steps.atom _ (by simp [Named.Op.lower]) ?_⟩
  simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,((scalar_holds ..).mp h.1),((scalar_holds ..).mp h.2.1)]
  window_close

private theorem countSelect (w : Window) (fp d : ℕ) (hf : 257<fp) (slot : fp+54<w.hi) (cap : d<w.hi) :
    Top.PRule w (.ifPos 154 (writeParent 54 153) (writeParent 54 152)) {155,fp+54,ctl}
      [reg 14 fp,reg 152 d,reg 153 d,scalar 154 ((d:ℤ)-d)] [field fp 54 (min d d)] 6 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (chooseLeft fp d d hf) rfl)
  intro u h
  have key : u 154=0 := by simpa using (scalar_holds ..).mp h.2.2.2.1
  obtain ⟨v,j,st,_⟩ := write_parent_in w fp 54 d 152 (by decide) hf slot (Top.bitsBelow cap) u ⟨h.1,h.2.1,trivial⟩
  exact ⟨_,_,Steps.ifFalse (r := (154:R)) (by change ¬0<u 154; omega) (by change 256<w.hi; omega)
    (by change bits (u 154) ≤ _; rw [key]; exact Nat.zero_le _) st⟩

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_read_fields); (· intro i h; simp [countWrites] at *; omega)))
theorem glueCountdown (w : Window) (fp d : ℕ) (hf : 257<fp) (slots : fp+96≤w.hi) (cap : d<w.hi) :
    Top.PRule w (code (seqs countParts)) (countWrites fp) [reg 14 fp,field fp 1 d,field fp 9 d]
      [field fp 55 d,field fp 54 (min d d),reg 234 (min d d)] 22 := by
  change Top.PRule w (seqs [code (SlideWorkspace.move 55 1),readParent 1 152,readParent 9 153,
    op (.sub 154 152 153),.ifPos 154 (writeParent 54 153) (writeParent 54 152),readParent 54 234]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 6+(3+(3+(1+(6+(3+0)))))) ?_ (by decide)
  adv (glueMove w fp 55 1 d hf (by omega) (by omega) (Top.abBelow cap))
  adv (read_parent_in w fp 1 d 152 hf (by omega) (Top.bitsBelow cap))
  adv (read_parent_in w fp 9 d 153 hf (by omega) (Top.bitsBelow cap))
  adv (countTestIn w d cap (by omega))
  adv (countSelect w fp d hf (by omega) cap)
  apply Top.advanceP (read_parent_in w fp 54 (min d d) 234 hf (by omega) (Top.bitsBelow (by simpa using cap)))
  · slide_read_sources <;> apply (park_scalar ..).mpr <;> simp [show ctl=256 from rfl] <;> omega
  · intro i h; simp [countWrites] at *; omega
  exact Top.finishP (by slide_read_sources <;> apply (park_scalar ..).mpr <;> simp [show ctl=256 from rfl] <;> omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
