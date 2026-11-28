import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCollect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open private SlideInvoke.ledgerWithTag SlideInvoke.flagStep from LinftySVP.Layered.Impl.ReduceBasis.SlideInvokeReturn

structure ReportFits (w : Window) (old pk : ℕ) (y : Report) : Prop where
  bill : (old+y.ops).size ≤ (w.env 0).width
  peak : (max pk y.peak).size ≤ (w.env 0).width
  desc : y.desc.size ≤ (w.env 0).width
  data : y.data.size ≤ (w.env 0).width
  count : y.count.size ≤ (w.env 0).width
  tag : y.tag.size ≤ (w.env 0).width

private theorem taggedCollectP (w : Window) (fp old pk : ℕ) (y : Report) (hf : 257<fp)
    (frame : fp+13<w.hi) (wide : ReportFits w old pk y) :
    Top.PRule w (SlideWorkspace.collect 12 13) (ledgerWrites fp)
      (ledgerInputs fp old pk y.ops y.peak++[reg 233 y.tag])
      [field fp 12 (old+y.ops),field fp 13 (max pk y.peak),reg 233 y.tag] 15 := by
  let run := collectP w fp old pk y.ops y.peak hf frame wide.bill wide.peak
  exact Top.fillResultP (run.weaken (P' := SlideMemory.Known (ledgerInputs fp old pk y.ops y.peak++[reg 233 y.tag]))
    (fun u h => ((known_append _ _ u).mp h).1) (fun _ _ _ _ h => h) (fun _ => id) le_rfl)
    (PhysicalRule.uniform (SlideInvoke.ledgerWithTag fp old pk y hf))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· invoke_return_reads); (· intro i h; invoke_return_bounds)))
theorem resumePrefixP (w : Window) (fp cp old pk : ℕ) (hf : 257<fp) (sep : fp+96 ≤ cp) (room : cp+96<w.hi)
    (x : Low) (y : Report) (low : LowFits w x) (wide : ReportFits w old pk y) :
    Top.PRule w (seqs resumePrefix) (resumeArea fp) (resumeInputs fp cp old pk x y)
      (y.parent fp old pk++x.regs++[reg 233 y.tag]) 63 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+(18+(3+(3+(3+(3+(15+0)))))))))))) ?_ le_rfl
  adv (InstallWindow.loadWordP w cp 12 y.ops 216 (by omega) (by omega) ((Nat.size_le_size (Nat.le_add_left y.ops old)).trans wide.bill))
  adv (InstallWindow.loadWordP w cp 13 y.peak 217 (by omega) (by omega) ((Nat.size_le_size (le_max_right pk y.peak)).trans wide.peak))
  adv (InstallWindow.loadWordP w cp 14 y.desc 230 (by omega) (by omega) wide.desc)
  adv (InstallWindow.loadWordP w cp 15 y.data 231 (by omega) (by omega) wide.data)
  adv (InstallWindow.loadWordP w cp 16 y.count 232 (by omega) (by omega) wide.count)
  adv (InstallWindow.loadWordP w cp 17 y.tag 233 (by omega) (by omega) wide.tag)
  adv (restoreLowP w cp 81 x (by omega) (by omega) low)
  adv (Top.loadP w cp 80 fp 3 (by omega) (by omega) (by omega))
  adv (InstallWindow.storeWordP w fp 14 y.desc 230 (by decide) hf (by omega) wide.desc)
  adv (InstallWindow.storeWordP w fp 15 y.data 231 (by decide) hf (by omega) wide.data)
  adv (InstallWindow.storeWordP w fp 16 y.count 232 (by decide) hf (by omega) wide.count)
  adv (taggedCollectP w fp old pk y hf (by omega) wide)
  exact Top.finishP (by invoke_return_reads)

theorem resumeP (w : Window) (flag : Bool) (fp cp old pk : ℕ) (hf : 257<fp) (sep : fp+96 ≤ cp)
    (room : cp+96<w.hi) (x : Low) (y : Report) (low : LowFits w x) (wide : ReportFits w old pk y) :
    Top.PRule w (seqs (resumeTexts flag)) (resumeArea fp) (resumeInputs fp cp old pk x y)
      (y.parent fp old pk++(returnedLow flag x y).regs) (if flag then 65 else 63) := by
  let first := resumePrefixP w fp cp old pk hf sep room x y low wide
  apply recoverPaid (SlideInvoke.resume flag fp cp old pk hf sep x y)
  intro u hu
  obtain ⟨v,i,st,_,_,res⟩ := first u hu
  cases flag with
  | false =>
    exact ⟨v,i+(0+0),SlideLink.steps resumePrefix _ (st.seq ((Steps.skip w v).seq (Steps.skip w v)))⟩
  | true =>
    have raw : Top.PRule w (Layered.block [.const 152 0,.add 9 233 152]) {9,152} [reg 233 y.tag] [reg 9 y.tag] 2 := by
      apply Top.fillBlockP _ _ (PhysicalRule.uniform (SlideInvoke.flagStep y.tag))
      intro u h
      simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
      simp [safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,h]
      (repeat' apply And.intro) <;> first | exact wide.tag | window_close
    obtain ⟨v',j,last,_,_,_⟩ := raw v ((known_append _ _ _).mp res).2
    exact ⟨v',i+(j+0),SlideLink.steps resumePrefix _ (st.seq (last.seq (Steps.skip w v')))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
