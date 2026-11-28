import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitDecrementV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactBranchHistoryV6
import LinftySVP.Layered.Impl.ReduceBasis.TopPublicRound
import LinftySVP.Layered.Impl.ReduceBasis.Kern2Support

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

theorem read_parent_in (w : Window) (fp s n : ℕ) (r : R) (hp : 257<fp)
    (slot : fp+s<w.hi) (word : bits (n:ℤ) ≤ (w.env 0).width) :
    Top.PRule w (readParent s r) {155,r.val} [reg 14 fp,field fp s n] [reg r.val n] 3 := by
  apply Kern2.paidP (SlideStraightCost.paid (read_parent fp s n r hp) (show _=some 3 from rfl))
  intro u h
  simp only [known_cons,known_nil,and_true,reg,field,scalar_holds] at h
  obtain ⟨a,b⟩ := h
  have loc : ((fp:ℤ)+s).toNat=fp+s := by omega
  have ne : fp+s≠155 := by omega
  have bitsN : addressBits n ≤ (w.env 0).width := word
  refine ⟨_,_,Steps.block _ ?_⟩
  simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
    Op.eval,Finsupp.update_apply,a,b,loc,ne]
  window_close

theorem write_parent_in (w : Window) (fp s n : ℕ) (r : R) (nr : r.val≠155) (hp : 257<fp)
    (slot : fp+s<w.hi) (word : bits (n:ℤ) ≤ (w.env 0).width) :
    Top.PRule w (writeParent s r) {155,fp+s} [reg 14 fp,reg r.val n] [field fp s n] 3 := by
  apply Kern2.paidP (SlideStraightCost.paid (write_parent fp s n r nr) (show _=some 3 from rfl))
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  obtain ⟨a,b⟩ := h
  have bitsN : addressBits n ≤ (w.env 0).width := word
  refine ⟨_,_,Steps.block _ ?_⟩
  simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
    Op.eval,Finsupp.update_apply,a,b,(by omega),nr]
  window_close

local macro "parent_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp [show ctl=256 from rfl] <;> omega))
local macro "parent_sub" : tactic => `(tactic|
  (intro i h; simp [show ctl=256 from rfl,decrementWrites,closeWrites] at h ⊢; omega))

set_option hygiene false in local macro "adv " t:term : tactic => `(tactic| (apply Top.advanceP $t; (· parent_reads); (· parent_sub)))
theorem decrease_parent_in (w : Window) (fp slot n : ℕ) (hf : 257<fp) (room : fp+96≤w.hi)
    (off : slot<96) (below : n<w.hi) :
    Top.PRule w (code (SlideWorkspace.subNat slot slot 41)) {152,153,155,ctl,fp+slot}
      [reg 14 fp,field fp slot n,field fp 41 1] [field fp slot (n-1)] 14 := by
  change Top.PRule w (seqs [readParent slot 152,readParent 41 153,op (.sub 152 152 153),
    .ifPos 152 .skip (op (.const 152 0)),writeParent slot 152]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(1+(4+(3+0))))) ?_ (by decide)
  adv (read_parent_in w fp slot n 152 hf (by omega) (Top.bitsBelow below))
  adv (read_parent_in w fp 41 1 153 hf (by omega) (Top.bitsBelow (by omega)))
  adv (Top.differenceP w n 1 (by omega) below (by omega))
  adv (Top.clipP w n 1 (by omega) below (by omega))
  adv (write_parent_in w fp slot (n-1) 152 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  exact Top.finishP (by parent_reads)

theorem decrement_visit_in (w : Window) (fp rank left : ℕ) (hf : 257<fp) (room : fp+96≤w.hi)
    (rankTop : rank<w.hi) (leftTop : left<w.hi) :
    Top.PRule w (code (seqs decrementParts)) (decrementWrites fp)
      [reg 14 fp,field fp 55 rank,field fp 54 left,field fp 41 1]
      [field fp 55 (rank-1),field fp 54 (left-1),reg 234 (left-1)] 31 := by
  change Top.PRule w (seqs [code (SlideWorkspace.subNat 55 55 41),
    code (SlideWorkspace.subNat 54 54 41),readParent 54 234]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 14+(14+(3+0))) ?_ (by decide)
  adv (decrease_parent_in w fp 55 rank hf room (by decide) rankTop)
  adv (decrease_parent_in w fp 54 left hf room (by decide) leftTop)
  adv (read_parent_in w fp 54 (left-1) 234 hf (by omega) (Top.bitsBelow (by omega)))
  exact Top.finishP (by parent_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
