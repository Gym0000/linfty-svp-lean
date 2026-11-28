import LinftySVP.Layered.Impl.ReduceBasis.MVExactGluePlanes

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private initial_registers from LinftySVP.Layered.Impl.ReduceBasis.MVExactInitialV3
open private clear_controls from LinftySVP.Layered.Impl.ReduceBasis.MVExactFrameOpsV3

private theorem initialRegsIn (w : Window) (fp : ℕ) (hf : 257<fp) (slots : fp+96<w.hi) :
    Top.PRule w (code (block ConditionProgram.initOps)) {14,150,151} [reg 168 fp]
      [reg 14 fp,reg 151 (fp+96)] 4 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (initial_registers fp) rfl)
  intro u h
  have ptr : u 168=(fp:ℤ) := (scalar_holds ..).mp h.1
  let os : Ops := [.const 150 0,.add 14 168 150,.const 151 96,.add 151 14 151]
  apply glueLinear (os := os) rfl
  simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,ptr]
  window_close

private theorem setIn (w : Window) (fp i z : ℕ) (hf : 257<fp) (endAt : fp+i<w.hi) (small : z<w.hi) :
    Top.PRule w (code (SlideWorkspace.set i z)) {152,155,fp+i} [reg 14 fp] [field fp i z] 4 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (set_parent fp i z) rfl)
  intro u h
  have ptr : u 14=(fp:ℤ) := (scalar_holds ..).mp h.1
  let os : Ops := [.const 152 z,.const 155 i,.add 155 14 155,.store 155 152]
  have loc : ((fp:ℤ)+i).toNat=fp+i := by omega
  apply glueLinear (os := os) rfl
  simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,ptr,loc]
  window_close

set_option hygiene false in local macro "adv₃ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_read_fields); (· intro i h; simp [enterWrites] at h ⊢; omega)))
private theorem enterIn (w : Window) (fp : ℕ) (hf : 257<fp) (slots : fp+96<w.hi) :
    Top.PRule w (code SlideCalls.enterNested) (enterWrites fp) [reg 14 fp]
      (initialControls fp++initialLedger fp) 26 := by
  let os : Ops := [.const 15 0,.const 16 0,.const 17 0,.const 18 0,.const 19 0,.const 24 0]
  have clear := ShortPage.recoverPaid (SlideStraightCost.paid clear_controls (show _=some 6 from rfl)) (w := w) (by
    intro u _
    refine ⟨_,_,Steps.block os ?_⟩
    simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]
    window_close)
  change Top.PRule w (.seq (block os) (seqs [code (SlideWorkspace.set 12 0),code (SlideWorkspace.set 13 0),
    code (SlideWorkspace.set 17 0),code (SlideWorkspace.set 40 0),code (SlideWorkspace.set 41 1)])) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 6+(4+(4+(4+(4+(4+0)))))) ?_ (by decide)
  apply Top.advanceP clear
  · slide_read_sources
  · intro i h; simp [enterWrites] at h ⊢; omega
  adv₃ (setIn w fp 12 0 hf (by omega) (by omega))
  adv₃ (setIn w fp 13 0 hf (by omega) (by omega))
  adv₃ (setIn w fp 17 0 hf (by omega) (by omega))
  adv₃ (setIn w fp 40 0 hf (by omega) (by omega))
  adv₃ (setIn w fp 41 1 hf (by omega) (by omega))
  exact Top.finishP (by unfold initialControls initialLedger; glue_read_fields)

local macro "init_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp (config := {failIfUnchanged := false}) [enterWrites,initialWrites] <;> omega))
local macro "init_sub" : tactic => `(tactic|
  (intro q h; simp [initialWrites,parentWrites,Face.bankArea] at h ⊢; omega))

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold initialInput; init_reads); (· intro q h; simp [initialWrites] at h ⊢; omega)))
private theorem initialIn (w : Window) (p m d count fp : ℕ) (hf : 257<fp) (slots : fp+96<w.hi)
    (mh : m<w.hi) (dh : d<w.hi) (ch : count<w.hi) (ph : p<w.hi) :
    Top.PRule w (code (seqs initialParts)) (initialWrites fp) (initialInput p m d count fp)
      (initialFrame p m d count fp) 19 := by
  change Top.PRule w (seqs [code (block ConditionProgram.initOps),writeParent 0 160,writeParent 1 161,
    writeParent 2 164,writeParent 9 251,writeParent 11 151]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 4+(3+(3+(3+(3+(3+0)))))) ?_ (by decide)
  adv₂ (initialRegsIn w fp hf slots)
  adv₂ (write_parent_in w fp 0 m 160 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv₂ (write_parent_in w fp 1 d 161 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv₂ (write_parent_in w fp 2 p 164 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv₂ (write_parent_in w fp 9 count 251 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv₂ (write_parent_in w fp 11 (fp+96) 151 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  exact Top.finishP (by unfold initialFrame; init_reads)

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold initialControls initialLedger initialFrame; init_reads); (· init_sub)))
theorem glueStartFrame (w : Window) (p m d count fp : ℕ) (hf : 257<fp)
    (endAt : fp+96+2*(d*d)<w.hi) (mh : m<w.hi) (dh : d<w.hi) (ch : count<w.hi) (ph : p<w.hi) :
    Top.PRule w (code ConditionProgram.startFrame) (parentWrites fp) (initialInput p m d count fp)
      (startFields p m d count fp) 104 := by
  let rest := seqs [code SlideCalls.enterNested,
    code (SlideWorkspace.set 14 0),code (SlideWorkspace.set 15 0),code (SlideWorkspace.set 16 0),
    code (SlideWorkspace.set 56 0),code (SlideWorkspace.set 57 0),code (SlideWorkspace.set 58 0),
    code (SlideWorkspace.set 72 3),code (SlideWorkspace.set 74 5),code (SlideCalls.matrix 10 1 1)]
  change Top.PRule w (SlideLink.before [code (block ConditionProgram.initOps),writeParent 0 160,
    writeParent 1 161,writeParent 2 164,writeParent 9 251,writeParent 11 151] rest) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 19+(26+(4+(4+(4+(4+(4+(4+(4+(4+(27+0))))))))))) ?_ (by decide)
  have first := initialIn w p m d count fp hf (by omega) mh dh ch ph
  change Top.PRule w (seqs [code (block ConditionProgram.initOps),writeParent 0 160,
    writeParent 1 161,writeParent 2 164,writeParent 9 251,writeParent 11 151]) _ _ _ _ at first
  apply Top.advanceListP (ts := [code (block ConditionProgram.initOps),writeParent 0 160,writeParent 1 161,
    writeParent 2 164,writeParent 9 251,writeParent 11 151]) first
  · slide_read_sources
  · init_sub
  change Top.PFrag w (.seq (code SlideCalls.enterNested) _) _ _ _ _
  apply Top.advanceP (enterIn w fp hf (by omega))
  · unfold initialFrame; init_reads
  · intro q h; simp [enterWrites,parentWrites,Face.bankArea] at h ⊢; omega
  adv (setIn w fp 14 0 hf (by omega) (by omega))
  adv (setIn w fp 15 0 hf (by omega) (by omega))
  adv (setIn w fp 16 0 hf (by omega) (by omega))
  adv (setIn w fp 56 0 hf (by omega) (by omega))
  adv (setIn w fp 57 0 hf (by omega) (by omega))
  adv (setIn w fp 58 0 hf (by omega) (by omega))
  adv (setIn w fp 72 3 hf (by omega) (by omega))
  adv (setIn w fp 74 5 hf (by omega) (by omega))
  adv (glueMatrix w fp 10 1 1 d d (fp+96) hf (by decide) (by decide) (by decide) (by decide)
    (by omega) (by decide) (by decide) (by decide) dh dh endAt)
  exact Top.finishP (by unfold startFields initialControls initialLedger initialFrame; init_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
