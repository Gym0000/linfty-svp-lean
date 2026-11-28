import LinftySVP.Layered.Impl.ReduceBasis.MVExactFrameOpsV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open ArrayAudit (facts)

def initialParts : List Text := [block ConditionProgram.initOps,SlideWorkspace.put 0 160,
  SlideWorkspace.put 1 161,SlideWorkspace.put 2 164,SlideWorkspace.put 9 251,SlideWorkspace.put 11 151]
def initialWrites (fp : ℕ) : Finset ℕ := {14,150,151,155,fp,fp+1,fp+2,fp+9,fp+11}
def initialInput (p m d count fp : ℕ) := [reg 160 m,reg 161 d,reg 164 p,reg 251 count,reg 168 fp]
def initialFrame (p m d count fp : ℕ) :=
  [reg 14 fp,field fp 0 m,field fp 1 d,field fp 2 p,field fp 9 count,field fp 11 (fp+96)]

private theorem initial_registers (fp : ℕ) :
    Rule (code (block ConditionProgram.initOps)) {14,150,151} [reg 168 fp]
      [reg 14 fp,reg 151 (fp+96)] := by
  change Rule (block [.const 150 0,.add 14 168 150,.const 151 96,.add 151 14 151]) _ _ _
  apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
  · intro u v a b
    have bv : v 168=(fp : ℤ) := by simpa [SlideMemory.Known,reg] using b
    simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,(by simpa [SlideMemory.Known,reg] using a),bv]
  · intro u h
    refine ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [SlideMemory.Known,reg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,(by simpa [SlideMemory.Known,reg] using h)]

local macro "init_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp (config := {failIfUnchanged := false}) [enterWrites,initialWrites] <;> omega))
local macro "init_sub" : tactic => `(tactic|
  (intro q h; simp [initialWrites,parentWrites,Face.bankArea] at h ⊢; omega))

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold initialInput; init_reads); (· intro q h; simp [initialWrites] at h ⊢; omega)))
private theorem initial_rule (p m d count fp : ℕ) (hf : 257<fp) :
    Rule (code (seqs initialParts)) (initialWrites fp) (initialInput p m d count fp)
      (initialFrame p m d count fp) := by
  change Rule (seqs [code (block ConditionProgram.initOps),writeParent 0 160,writeParent 1 161,
    writeParent 2 164,writeParent 9 251,writeParent 11 151]) _ _ _
  apply beginRule
  adv₂ (initial_registers fp)
  adv₂ (write_parent fp 0 m 160 (by decide))
  adv₂ (write_parent fp 1 d 161 (by decide))
  adv₂ (write_parent fp 2 p 164 (by decide))
  adv₂ (write_parent fp 9 count 251 (by decide))
  adv₂ (write_parent fp 11 (fp+96) 151 (by decide))
  exact finishRule (by unfold initialFrame; init_reads)

def startFields (p m d count fp : ℕ) :=
  initialControls fp++initialLedger fp++
    [field fp 0 m,field fp 1 d,field fp 2 p,field fp 9 count,field fp 10 (fp+96),
      field fp 11 (fp+96+2*(d*d)),field fp 14 0,field fp 15 0,field fp 16 0,
      field fp 56 0,field fp 57 0,field fp 58 0,field fp 72 3,field fp 74 5]

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold initialControls initialLedger initialFrame; init_reads); (· init_sub)))
/-- The complete original frame initializer, including empty history,
initialized low controls, constants and the real two-word change allocation. -/
theorem start_frame_rule (p m d count fp : ℕ) (hf : 257<fp) :
    Rule (code ConditionProgram.startFrame) (parentWrites fp) (initialInput p m d count fp)
      (startFields p m d count fp) := by
  let rest := seqs [code SlideCalls.enterNested,
    code (SlideWorkspace.set 14 0),code (SlideWorkspace.set 15 0),code (SlideWorkspace.set 16 0),
    code (SlideWorkspace.set 56 0),code (SlideWorkspace.set 57 0),code (SlideWorkspace.set 58 0),
    code (SlideWorkspace.set 72 3),code (SlideWorkspace.set 74 5),code (SlideCalls.matrix 10 1 1)]
  change Rule (SlideLink.before [code (block ConditionProgram.initOps),writeParent 0 160,
    writeParent 1 161,writeParent 2 164,writeParent 9 251,writeParent 11 151] rest) _ _ _
  apply beginRule
  have first := initial_rule p m d count fp hf
  change Rule (seqs [code (block ConditionProgram.initOps),writeParent 0 160,
    writeParent 1 161,writeParent 2 164,writeParent 9 251,writeParent 11 151]) _ _ _ at first
  apply advanceList first
  · slide_read_sources
  · init_sub
  change Fragment (.seq (code SlideCalls.enterNested) _) _ _ _
  apply advance (SlideMemory.uniformPaid (enter_uniform fp hf))
  · unfold initialFrame; init_reads
  · intro q h; simp [enterWrites,parentWrites,Face.bankArea] at h ⊢; omega
  adv (set_parent fp 14 0)
  adv (set_parent fp 15 0)
  adv (set_parent fp 16 0)
  adv (set_parent fp 56 0)
  adv (set_parent fp 57 0)
  adv (set_parent fp 58 0)
  adv (set_parent fp 72 3)
  adv (set_parent fp 74 5)
  adv (matrix_parent fp 10 1 1 d d (fp+96) hf (by decide) (by decide) (by decide) (by decide))
  exact finishRule (by unfold startFields initialControls initialLedger initialFrame; init_reads)

/-- Starting from the installed seed, every initializer has one uniform
budget and the original basis is retained below the parent's new frame. -/
theorem start_uniform {m d} (p : ℕ) (B : Mat m d) (count : ℕ) (hp : 257<p) :
    let fp := p+2*m*d
    Paid (code ConditionProgram.startFrame) (parentWrites fp)
      (Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount count)))
      (fun v => Known (startFields p m d count fp) v ∧ SlideInstall.Data (SlideWire.word B) p v) 104 := by
  intro fp
  obtain ⟨b,run⟩ := SlideStraightCost.paid (start_frame_rule p m d count fp (by (dsimp [fp]; omega))) (ok := by rfl)
  refine ⟨b,fun w fit u pre => ?_⟩
  obtain ⟨seed,k⟩ := Condition.raw_of_count p hp B count pre
  obtain ⟨mat,arena⟩ := Rank.seeded p hp B seed
  have input : Known (initialInput p m d count fp) u := by
    simp only [initialInput,known_cons,known_nil,and_true,reg,scalar_holds]
    exact ⟨mat.height,mat.columns,mat.first,k,arena⟩
  obtain ⟨v,j,st,paid,fr,out⟩ := run w fit u input
  refine ⟨v,j,st,paid,fr,out,?_⟩
  intro i
  have endeq : 2*m*d=2*(m*d) := by ring
  exact (fr _ (by simp [parentWrites,Face.bankArea,fp]; omega)).trans (((BasicPreparation.seed p hp B seed).words) i)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
