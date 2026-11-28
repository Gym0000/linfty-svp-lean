import LinftySVP.Layered.Impl.ReduceBasis.SlideInvokeFields

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInvoke
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

structure Report where
  ops : ℕ
  peak : ℕ
  desc : ℕ
  data : ℕ
  count : ℕ
  tag : ℕ

def Report.fields (y : Report) (cp : ℕ) :=
  [field cp 12 y.ops,field cp 13 y.peak,field cp 14 y.desc,field cp 15 y.data,field cp 16 y.count,field cp 17 y.tag]

def resumePrefix := [SlideWorkspace.get 12 216,SlideWorkspace.get 13 217,SlideWorkspace.get 14 230,
  SlideWorkspace.get 15 231,SlideWorkspace.get 16 232,SlideWorkspace.get 17 233,SlideCalls.restore,
  SlideWorkspace.get 80 3,SlideWorkspace.put 14 230,SlideWorkspace.put 15 231,SlideWorkspace.put 16 232,
  SlideWorkspace.collect 12 13]
def resumeTexts (flag : Bool) := resumePrefix++[if flag then Layered.block [.const 152 0,.add 9 233 152] else .skip]
def resumeArea (fp : ℕ) := Finset.Ico 3 257 ∪ Finset.Ico (fp+12) (fp+17)

def resumeInputs (fp cp old pk : ℕ) (x : Low) (y : Report) :=
  [reg 3 cp,field cp 80 fp,field fp 12 old,field fp 13 pk]++y.fields cp++x.fields cp 81
def Report.parent (y : Report) (fp old pk : ℕ) :=
  [reg 3 fp,field fp 12 (old+y.ops),field fp 13 (max pk y.peak),field fp 14 y.desc,field fp 15 y.data,field fp 16 y.count]
def returnedLow (flag : Bool) (x : Low) (y : Report) := if flag then {x with r9 := y.tag} else x

private theorem ledgerWithTag (fp old pk : ℕ) (y : Report) (hf : 257<fp) :
    Rule (SlideWorkspace.collect 12 13) (ledgerWrites fp)
      (ledgerInputs fp old pk y.ops y.peak++[reg 233 y.tag])
      [field fp 12 (old+y.ops),field fp 13 (max pk y.peak),reg 233 y.tag] := by
  obtain ⟨b,run⟩ := ledgerRule fp old pk y.ops y.peak hf
  refine ⟨b,fun w fit u src => ?_⟩
  obtain ⟨pre,tag⟩ := (known_append _ _ _).mp src
  obtain ⟨v,j,st,bd,fr,out⟩ := run w fit u pre
  simp only [ledgerInputs,known_cons,known_nil,and_true,reg,field,scalar_holds] at pre
  let allFields : Store := fun i => some (u (fp+i))
  have entry : SlideFrame.At fp allFields u := ⟨pre.1,hf,fun _ _ hz => Option.some.inj hz⟩
  obtain ⟨b',other⟩ := SlideFrame.collect hf allFields old pk y.ops y.peak
    (congrArg some pre.2.1) (congrArg some pre.2.2.1)
  obtain ⟨z,_,step,_,precise,_⟩ := other b'.window b'.fits_window u ⟨entry,pre.2.2.2⟩
  have read : v 233=u 233 := by
    rw [uniqueMemory st step]; apply precise
    simp [SlideFrame.area,SlideFrame.regs,SlideCalls.frameWords,show ctl=256 from rfl]; omega
  exact ⟨v,j,st,bd,fr,out.1,out.2.1,(scalar_holds ..).mpr (read.trans ((scalar_holds ..).mp tag.1)),trivial⟩

macro "invoke_return_bounds" : tactic => `(tactic|
  (simp only [resumeArea,restoreArea,ledgerWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))
macro "invoke_return_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> invoke_return_bounds))
macro "invoke_return_step " t:term : tactic => `(tactic|
  (apply $t; (· invoke_return_reads); (· intro _ _; invoke_return_bounds)))

/-- Restore a caller on a literal nested return, including the old frame
pointer, six low registers, two history cursors, occurrence count and ledger. -/
theorem restore (fp cp old pk : ℕ) (hf : 257<fp) (sep : fp+96 ≤ cp) (x : Low) (y : Report) :
    Rule (seqs resumePrefix) (resumeArea fp) (resumeInputs fp cp old pk x y)
      (y.parent fp old pk++x.regs++[reg 233 y.tag]) := by
  apply beginRule
  invoke_return_step advance (loadField cp 12 y.ops 216 (by omega))
  invoke_return_step advance (loadField cp 13 y.peak 217 (by omega))
  invoke_return_step advance (loadField cp 14 y.desc 230 (by omega))
  invoke_return_step advance (loadField cp 15 y.data 231 (by omega))
  invoke_return_step advance (loadField cp 16 y.count 232 (by omega))
  invoke_return_step advance (loadField cp 17 y.tag 233 (by omega))
  invoke_return_step advance (restoreLow cp 81 x (by omega))
  invoke_return_step advance (loadField cp 80 fp 3 (by omega))
  invoke_return_step advance (store fp 14 y.desc 230 (by decide))
  invoke_return_step advance (store fp 15 y.data 231 (by decide))
  invoke_return_step advance (store fp 16 y.count 232 (by decide))
  invoke_return_step advance (ledgerWithTag fp old pk y hf)
  exact finishRule (by invoke_return_reads)

private theorem flagStep (n : ℕ) :
    Rule (Layered.block [.const 152 0,.add 9 233 152]) {9,152} [reg 233 n] [reg 9 n] := by
  apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
  · intro u v a b
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at a b
    simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,a,b]
  · intro u h; simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h ⊢
    exact ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress]),by
      simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h]⟩

theorem resume (flag : Bool) (fp cp old pk : ℕ) (hf : 257<fp) (sep : fp+96 ≤ cp) (x : Low) (y : Report) :
    PaidRule (seqs (resumeTexts flag)) (resumeArea fp) (resumeInputs fp cp old pk x y)
      (y.parent fp old pk++(returnedLow flag x y).regs) (if flag then 65 else 63) := by
  have base := restore fp cp old pk hf sep x y
  let pre := y.parent fp old pk++x.regs++[reg 233 y.tag]
  cases flag with
  | false =>
    apply SlideStraightCost.paid (ok := by rfl)
    apply SlideTidyFrame.seqBefore resumePrefix _ base
    apply (SlideSwitch.skip (resumeArea fp) (SlideMemory.Known pre)).weaken (fun _ h => h)
    intro u h
    apply Journal.read (j := Journal.entry pre) (fun _ hit => known_of_mem h hit)
    slide_read_sources
  | true =>
    apply SlideStraightCost.paid (ok := by rfl)
    apply SlideTidyFrame.seqBefore resumePrefix _ base
    apply beginRule
    apply advance (flagStep y.tag)
    · slide_read_sources
    · intro i hi; invoke_return_bounds
    exact finishRule (by invoke_return_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInvoke
