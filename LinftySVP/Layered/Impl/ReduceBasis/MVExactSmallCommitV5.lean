import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallRecordV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

private theorem resume_small (fp : ℕ) :
    Rule (code (block SlideAsk.resumeOps)) {14,150} [reg 19 fp] [reg 14 fp] := by
  let os : Ops := [.const 150 0,.add 14 19 150]
  change Rule (block os) _ _ _
  apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
  · intro u v h g
    simp [SlideMemory.Known,reg] at h g
    simp [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,h,g]
  · intro u h
    simp [SlideMemory.Known,reg] at h ⊢
    refine ⟨evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h]

local macro "commit_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; simp [collectWrites,show ctl=256 from rfl] <;> omega)
    | (apply park_plane; intro i lo hi; simp [collectWrites,show ctl=256 from rfl]; omega)))

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold askSaved; commit_reads); (· decide)))
theorem restore_small (fp : ℕ) (hf : 257<fp) :
    Rule (code (seqs (loads 88))) {15,16,17,18,19,24,155} (reg 14 fp::askSaved fp) (initialControls fp) := by
  change Rule (seqs [readParent 88 15,readParent 89 16,readParent 90 17,readParent 91 18,
    readParent 92 19,readParent 93 24]) _ _ _
  apply beginRule
  adv₂ (read_parent fp 88 0 15 hf)
  adv₂ (read_parent fp 89 0 16 hf)
  adv₂ (read_parent fp 90 0 17 hf)
  adv₂ (read_parent fp 91 0 18 hf)
  adv₂ (read_parent fp 92 0 19 hf)
  adv₂ (read_parent fp 93 0 24 hf)
  exact finishRule (by unfold initialControls; commit_reads)

private theorem patch_small (rp bp : ℕ) :
    Rule (block SlideDurable.patchOps) {140,142,rp+2}
      [reg 140 rp,reg 141 bp] [field rp 2 bp] := by
  have addr : ((rp:ℤ)+2).toNat=rp+2 := by omega
  apply Fragment.uniformBlock (det := by simp [SlideDurable.patchOps,Named.Op.lower])
  · intro u v h g
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h g
    simp [SlideDurable.patchOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,h.1,h.2,g.1,g.2]
  · intro u h
    simp only [known_cons,known_nil,and_true,reg,field,scalar_holds] at h ⊢
    refine ⟨evalBlock_frame (by simp [SlideDurable.patchOps,writesIn,Named.Op.lower,bank,Op.writeAddress,
      Op.eval,Finsupp.update_apply,h.1,addr]),?_⟩
    simp [SlideDurable.patchOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2,addr]

def commitArgs (fp rp m d old pk fee peak : ℕ) :=
  [reg 19 fp,reg 216 fee,reg 217 peak,field fp 0 m,field fp 55 d,field fp 12 old,field fp 13 pk,
    field fp 14 rp,field fp 16 0,field fp 51 (rp+5+d),field fp 52 (rp+5)]++askSaved fp

def commitResult (fp rp m d old pk fee peak : ℕ) :=
  initialControls fp++[field fp 12 (old+fee),field fp 13 (max pk peak),field fp 14 (rp+5),
    field fp 15 (askWork rp m d),field fp 16 1,field fp 21 (rp+5),field rp 2 (rp+5+d)]

def commitWrites (fp rp : ℕ) := Face.bankArea ∪ {fp+12,fp+13,fp+14,fp+15,fp+16,fp+21,fp+53,rp+2}

local macro "commit_sub" : tactic => `(tactic|
  (intro i h; simp [commitWrites,Face.bankArea,collectWrites,show ctl=256 from rfl] at h ⊢; omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold commitArgs initialControls; commit_reads); (· commit_sub)))
theorem small_parent_commit (fp rp m d old pk fee peak : ℕ) (hf : 257<fp) (fresh : fp+96 ≤ rp) :
    PaidRule (code (seqs (SlideAsk.returnTexts 0 55 21))) (commitWrites fp rp)
      (commitArgs fp rp m d old pk fee peak) (commitResult fp rp m d old pk fee peak) 87 := by
  apply SlideStraightCost.paid (ok := rfl)
  change Rule (seqs [code (block SlideAsk.resumeOps),code (seqs (loads 88)),code (SlideWorkspace.collect 12 13),
    readParent 14 140,readParent 51 141,block SlideDurable.patchOps,code (SlideWorkspace.twoWords 53 0 55),
    code (SlideWorkspace.addSlot 15 51 53),code (SlideWorkspace.offset 14 14 5),code (SlideWorkspace.offset 16 16 1),
    code (SlideWorkspace.move 21 52)]) _ _ _
  apply beginRule
  apply advance (resume_small fp)
  · unfold commitArgs; commit_reads
  · commit_sub
  apply advance (restore_small fp hf)
  · unfold commitArgs askSaved; commit_reads
  · commit_sub
  adv (collect_uniform fp old pk fee peak hf)
  adv (read_parent fp 14 rp 140 hf)
  adv (read_parent fp 51 (rp+5+d) 141 hf)
  apply advance (patch_small rp (rp+5+d))
  · commit_reads
  · commit_sub
  adv (two_parent fp 53 0 55 m d hf)
  adv (add_parent fp 15 51 53 (rp+5+d) (2*(m*d)) hf)
  adv (offset_parent fp 14 14 rp 5 hf)
  adv (offset_parent fp 16 16 0 1 hf)
  adv (move_parent fp 21 52 (rp+5) hf)
  have endPos : rp+5+d+2*(m*d)=askWork rp m d := by unfold askWork; omega
  exact finishRule (by unfold commitResult initialControls; rw [←endPos]; commit_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
