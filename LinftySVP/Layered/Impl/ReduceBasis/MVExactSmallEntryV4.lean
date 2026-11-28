import LinftySVP.Layered.Impl.ReduceBasis.MVExactChildLayoutV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

local macro "small_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))

private theorem half_regs (r : ℕ) : Rule (block [.const 153 1,.add 152 152 153,.const 153 2,.ediv 152 152 153])
    {152,153} [reg 152 r] [reg 152 (half r)] := by
  apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
  · intro u v h g
    simp [SlideMemory.Known,reg] at h g
    simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,h,g]
  · intro u h
    simp [SlideMemory.Known,reg] at h ⊢
    refine ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h,half]

def routeHead := [ConditionProgram.halfRank,SlideWorkspace.get 55 161,block Condition.routeOps]
def routeWrites (parent : ℕ) : Finset ℕ := {150,152,153,155,161,parent+5}

def smallSetupParts := [SlideWorkspace.move 76 11,SlideWorkspace.move 14 11,
  SlideWorkspace.offset 15 11 5,SlideWorkspace.twoWords 71 0 55,SlideWorkspace.addSlot 71 71 55,
  SlideWorkspace.addSlot 11 15 71,SlideWorkspace.set 16 0]

def smallSetupWrites (parent : ℕ) : Finset ℕ := {152,153,155,parent+76,parent+14,parent+15,parent+71,parent+11,parent+16}
def smallReady (parent cur m r : ℕ) := [field parent 76 cur,field parent 14 cur,field parent 15 (cur+5),
  field parent 11 (cur+5+(2*(m*r)+r)),field parent 16 0]

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· small_reads); (· intro i h; simp [smallSetupWrites] at h ⊢; omega)))
theorem small_setup_uniform (parent cur m r : ℕ) (hp : 257<parent) :
    PaidRule (code (seqs smallSetupParts)) (smallSetupWrites parent)
      [reg 14 parent,field parent 0 m,field parent 55 r,field parent 11 cur] (smallReady parent cur m r) 55 := by
  apply SlideStraightCost.paid (ok := rfl)
  change Rule (seqs (smallSetupParts.map code)) _ _ _
  apply beginRule
  adv (move_parent parent 76 11 cur hp)
  adv (move_parent parent 14 11 cur hp)
  adv (offset_parent parent 15 11 cur 5 hp)
  adv (two_parent parent 71 0 55 m r hp)
  adv (add_parent parent 71 71 55 (2*(m*r)) r hp)
  adv (add_parent parent 11 15 71 (cur+5) (2*(m*r)+r) hp)
  adv (set_parent parent 16 0)
  exact finishRule (by unfold smallReady; small_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
