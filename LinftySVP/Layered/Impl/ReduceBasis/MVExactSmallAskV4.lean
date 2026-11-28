import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallEntryV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactChildSeedV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactProductV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open ArrayAudit (facts)

def askSaved (fp : ℕ) := [field fp 88 0,field fp 89 0,field fp 90 0,field fp 91 0,field fp 92 0,field fp 93 0]
def saveWrites (fp : ℕ) := insert 155 (Finset.Ico (fp+88) (fp+94))

local macro "ask_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold initialControls; ask_reads); (· intro i h; simp [saveWrites] at h ⊢; omega)))
private theorem save_six (fp : ℕ) (hf : 257 < fp) :
    PaidRule (code (seqs (saves 88))) (saveWrites fp) (initialControls fp) (askSaved fp) 18 := by
  apply SlideStraightCost.paid (ok := rfl)
  change Rule (seqs [writeParent 88 15,writeParent 89 16,writeParent 90 17,
    writeParent 91 18,writeParent 92 19,writeParent 93 24]) _ _ _
  apply beginRule
  adv (write_parent fp 88 0 15 (by decide))
  adv (write_parent fp 89 0 16 (by decide))
  adv (write_parent fp 90 0 17 (by decide))
  adv (write_parent fp 91 0 18 (by decide))
  adv (write_parent fp 92 0 19 (by decide))
  adv (write_parent fp 93 0 24 (by decide))
  exact finishRule (by unfold askSaved; ask_reads)

def physicalCallWords (fp rp dst work m d : ℕ) :=
  [reg 19 fp,reg 14 rp,reg 15 dst,reg 16 work,reg 17 m,reg 18 d]
def askEnterWrites : Finset ℕ := {14,19,150,160,161,162,164,165,166,167,168}

private theorem ask_enter (fp rp dst work m d : ℕ) :
    Rule (code (block SlideAsk.enterOps)) askEnterWrites
      [reg 14 fp,reg 140 rp,reg 15 dst,reg 16 work,reg 17 m,reg 18 d]
      (physicalCallWords fp rp dst work m d++SlideAsk.rankRegs work m d) := by
  let os : Ops := [.const 150 0,.add 19 14 150,.add 14 140 150,.add 160 17 150,.add 161 18 150,.add 162 18 18,
    .add 164 16 150,.const 165 0,.const 166 0,.const 167 0,.mul 168 17 162,.add 168 16 168]
  change Rule (block os) _ _ _
  apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
  · intro u v hu hv
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at hu hv
    obtain ⟨uf,ur,ud,uw,um,un⟩ := hu
    obtain ⟨vf,vr,vd,vw,vm,vn⟩ := hv
    simp [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,uf,ur,ud,uw,um,un,vf,vr,vd,vw,vm,vn]
  · intro u h
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
    obtain ⟨f,a,b,c,e,g⟩ := h
    refine ⟨evalBlock_frame (by simp [askEnterWrites,os,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [os,physicalCallWords,SlideAsk.rankRegs,SlideMemory.Known,reg,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,f,a,b,c,e,g]
    ring_nf
    trivial

def askWork (cur m d : ℕ) := cur+5+(2*(m*d)+d)
def directAskArgs {m d} (D : Mat m d) (fp cur src : ℕ) := initialControls fp++
  [field fp 0 m,field fp 55 d,field fp 20 src,field fp 14 cur,field fp 15 (cur+5),
    field fp 11 (askWork cur m d),SlideMemory.basis src D]
def directAskReady {m d} (D : Mat m d) (fp cur : ℕ) :=
  let w := askWork cur m d
  physicalCallWords fp cur (cur+5) w m d++SlideAsk.rankRegs w m d++
    [SlideMemory.basis w D,SlideMemory.basis (cur+5+d) D,field fp 51 (cur+5+d),field fp 52 (cur+5)]++askSaved fp

def askSetupCost (m d : ℕ) := 6+(10+(SlideFrameCopy.copyFee (2*(m*d))+
  (SlideFrameCopy.copyFee (2*(m*d))+(18+(3+(3+(3+(3+(3+(12+0))))))))))


end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
