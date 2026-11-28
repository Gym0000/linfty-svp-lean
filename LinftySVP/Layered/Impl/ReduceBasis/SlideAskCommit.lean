import LinftySVP.Layered.Impl.ReduceBasis.SlideAskFields
import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryUniform
import LinftySVP.Layered.Impl.ReduceBasis.SlideLedgerCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
local notation "Bank" => SlideDescriptors.bank

def recordWords {m d} (B : Mat m d) (z : Coeff d) (rp zp bp ops : ℕ) :=
  [reg rp m,reg (rp+1) d,reg (rp+2) bp,reg (rp+3) zp,reg (rp+4) ops,coeff zp z,basis (zp+d) B]

theorem storedWords {m d} (B : Mat m d) (z : Coeff d) (rp zp ops : ℕ) (v : Memory) :
    SlideMemory.Known (recordWords B z rp zp (zp+d) ops) v ↔ SlideDurable.Stored rp zp ⟨m,d,B,z,ops⟩ v := by
  simp only [recordWords,known_cons,known_nil,and_true,reg,scalar_holds,SlideDurable.Stored,SlideDurable.Header]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ SlideInstall.Data z zp v ∧ SlideInstall.Data (SlideWire.word B) (zp+d) v) ↔ _
  tauto

private theorem patchRule {m d} (B : Mat m d) (z : Coeff d) (ops fp rp zp old : ℕ)
    (hf : 257<fp) (hr : 257<rp) (gap : rp+5 ≤ zp) :
    Rule (seqs SlideDurable.patchTexts) (SlideDurable.writes rp)
      ([reg 3 fp,field fp 14 rp,field fp 51 (zp+d)]++recordWords B z rp zp old ops)
      (recordWords B z rp zp (zp+d) ops) := by
  apply Fragment.weaken (uniformPaid (SlideDurable.relocate B z ops fp rp zp old hf hr gap))
  · intro u h; simp only [recordWords,List.cons_append,List.nil_append,known_cons,known_nil,and_true,
      reg,field,scalar_holds] at h
    exact ⟨h.1,h.2.1,h.2.2.1,⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩,h.2.2.2.2.2.2.2.2⟩
  · intro v h; exact (storedWords ..).mpr h

def resumeOps : Ops := [.const 150 0,.add 3 8 150]

private theorem resumeFrame (fp : ℕ) : Rule (Layered.block resumeOps) {150,3} [reg 8 fp] [reg 3 fp] := by
  apply Fragment.uniformBlock (det := by simp [resumeOps,Named.Op.lower])
  · intro u v h g; simp [SlideMemory.Known,reg] at h g
    simp [resumeOps,blockBudget,atomBudget,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,Finsupp.update_apply,h,g]
  · intro u h; simp [SlideMemory.Known,reg] at h ⊢
    exact ⟨evalBlock_frame (by simp [resumeOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),by
      simp [resumeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h]⟩

def returnTexts (ms ds os : ℕ) :=
  [Layered.block resumeOps,seqs (SlideMemory.loads 88),SlideWorkspace.collect 12 13]++SlideDurable.patchTexts++
  [SlideWorkspace.twoWords 53 ms ds,SlideWorkspace.addSlot 15 51 53,SlideWorkspace.offset 14 14 5,
    SlideWorkspace.offset 16 16 1,SlideWorkspace.move os 52]

def returnArea (fp rp os : ℕ) := Finset.Ico 3 257 ∪ {fp+12,fp+13,fp+14,fp+15,fp+16,fp+53,fp+os,rp+2}

def returnArgs {m d} (B : Mat m d) (z : Coeff d) (x : Low) (fp rp dst p ops old pk fee peak cnt ms ds : ℕ) :=
  [reg 8 fp,reg 216 fee,reg 217 peak,field fp ms m,field fp ds d,field fp 12 old,field fp 13 pk,
    field fp 14 rp,field fp 16 cnt,field fp 51 (dst+d),field fp 52 dst]++x.fields fp 88++recordWords B z rp dst p ops

def returned {m d} (B : Mat m d) (z : Coeff d) (x : Low) (fp rp dst ops old pk fee peak cnt os : ℕ) :=
  [reg 3 fp,field fp 12 (old+fee),field fp 13 (max pk peak),field fp 14 (rp+5),field fp 15 (dst+d+2*(m*d)),
    field fp 16 (cnt+1),field fp os dst]++x.regs++recordWords B z rp dst (dst+d) ops

macro "ask_bounds" : tactic => `(tactic|
  (simp only [returnArea,restoreArea,SlideDurable.writes,ledgerWrites,fieldWrites,SlideDescriptors.bank,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))
macro "ask_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; ask_bounds)
    | (apply park_plane; intro _ _ _; ask_bounds)
    | (apply parkCoeff; intro _ _ _; ask_bounds)))
macro "ask_commit_step " t:term : tactic => `(tactic|
  (apply $t; (· ask_reads); (· intro _ _; ask_bounds)))

/-- The literal suffix of ask restores the six saved controls and parent fp,
commits the returned ledger and relocates the record before advancing both cursors. -/
theorem commit {m d} (B : Mat m d) (z : Coeff d) (x : Low) (fp rp dst p ops old pk fee peak cnt ms ds os : ℕ)
    (hr : Apart fp rp 5) (payload : Apart fp dst (d+2*(m*d))) (hf : 257<fp) (gap : rp+5 ≤ dst)
    (hm : ms<12) (hd : ds<12) (ol : 17 ≤ os) (oh : os<40) :
    Rule (seqs (returnTexts ms ds os)) (returnArea fp rp os)
      (returnArgs B z x fp rp dst p ops old pk fee peak cnt ms ds)
      (returned B z x fp rp dst ops old pk fee peak cnt os) := by
  obtain ⟨rh,rs⟩ := hr
  obtain ⟨dh,zs⟩ := payload
  change rp+5 ≤ fp ∨ fp+96 ≤ rp at rs
  change dst+(d+2*(m*d)) ≤ fp ∨ fp+96 ≤ dst at zs
  apply beginRule
  ask_commit_step advance (resumeFrame fp)
  ask_commit_step advance (restoreLow fp 88 x hf)
  ask_commit_step advance (ledgerRule fp old pk fee peak hf)
  ask_commit_step advanceList (patchRule B z ops fp rp dst p hf rh gap)
  ask_commit_step advance (twoWords fp 53 ms ds m d hf)
  ask_commit_step advance (addField fp 15 51 53 (dst+d) (2*(m*d)) hf)
  ask_commit_step advance (offsetField fp 14 14 rp 5 hf)
  ask_commit_step advance (offsetField fp 16 16 cnt 1 hf)
  ask_commit_step advance (moveField fp os 52 dst hf)
  exact finishRule (by ask_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
