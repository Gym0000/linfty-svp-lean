import LinftySVP.Layered.Impl.Terminal.PendingBudget

/-! On a paid light-group setup, terminalReport performs both actual tests
and skips both the heavy builder and C2. No operand of either skipped text is read. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit

def phaseRegs : Finset ℕ := Finset.Icc 240 245 ∪ {120,121}
def lightRegs : Finset ℕ := phaseRegs ∪ {3,25,122,ctl}

theorem group_gate {w : Window} {m : Memory} {len : ℕ} (base : m 0=w.ptr) (size : m w.ptr=(len : ℤ))
    (phase : m (w.ptr+len+1+4)=1) (space : w.ptr+len+1+4 < w.hi) :
    let s := w.ptr+len+1
    let t := evalBlock Report.testOps m
    Steps w (block Report.testOps) m t 11 ∧ SameOutside phaseRegs m t ∧ Bootstrap.Restored s t ∧ t 120=1 ∧ t 121=0 := by
  let s := w.ptr+len+1
  have above := w.above; have low : 257<s := by dsimp [s]; omega
  obtain ⟨a,f,c⟩ := DirectoryBank.restore base size (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  obtain ⟨b,g,ph⟩ := DirectoryBank.load 120 c.spill ((f _ (by simp; omega)).trans phase) low space one
  let v := evalBlock (Machine.loadSlot 120 4) (evalBlock Machine.restore m)
  have read : v 120=1 := ph
  have literal : v 241=1 := (g 241 (by decide)).trans c.one
  let sub : Ops := [.sub 121 120 Machine.one]
  have safe : safeBlock w sub v := by simp [sub,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,read,literal,one]; omega
  have wrote : writesIn {121} sub v := by simp [sub,writesIn,Named.Op.lower,bank,Op.writeAddress]
  have h := evalBlock_frame wrote
  have run := Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ a b) (Steps.block _ safe)
  have eqn : evalBlock Report.testOps m=evalBlock sub v := by rw [Report.testOps,Merge.Signed.eval_append,Merge.Signed.eval_append]
  rw [eqn]
  have keep (i : ℕ) (ne : i ∉ ({245,120,121}:Finset ℕ)) := (g.union_trans h) i
    (by simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ne ⊢; tauto)
  exact ⟨run,((f.union_trans g).union_trans h).mono (by decide),⟨(keep 240 (by decide)).trans c.zero,
    (keep 241 (by decide)).trans c.one,(keep 242 (by decide)).trans c.two,(keep 243 (by decide)).trans c.three,
    (keep 244 (by decide)).trans c.spill⟩,(h 120 (by decide)).trans read,by simp [sub,evalBlock,Named.Op.lower,bank,Op.eval,read,literal]⟩

theorem paid_light (image : Image) (own : Installed image) {w : Window} {m : Memory} {len : ℕ} (base : m 0=w.ptr)
    (size : m w.ptr=(len : ℤ)) (phase : m (w.ptr+len+1+4)=1) (light : m (w.ptr+len+1+26)=1)
    (active : m 3=1) (space : w.ptr+len+1+26 < w.hi) :
    ∃ u, Steps w (livePart image) m u 25 ∧ SameOutside lightRegs m u ∧ u 25=0 ∧ u 3=0 := by
  let s := w.ptr+len+1
  have above := w.above; have low : 257<s := by dsimp [s]; omega
  have hi : ctl < w.hi := by change 256 < _; omega
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  obtain ⟨head,f,R,one,off⟩ := group_gate base size phase (by omega)
  let t := evalBlock Report.testOps m
  obtain ⟨read,g,flag⟩ := DirectoryBank.load 122 R.spill ((f _ (by simp [phaseRegs]; omega)).trans light) low space w1
  let v := evalBlock (Machine.loadSlot 122 26) t
  have work := Steps.ifTrue (r := (122 : Fin 256)) (b := Machine.buildBuckets) (by change 0 < v 122; rw [show v 122=1 from flag]; decide)
    hi (show bits (v 122) ≤ _ from flag ▸ w1) (Steps.skip w v)
  have positive := Steps.ifTrue (r := (120 : Fin 256)) (b := Machine.makeDirectory) (by change 0 < t 120; rw [show t 120=1 from one]; decide)
    hi (show bits (t 120) ≤ _ from one ▸ w1) (read.seq (work.seq (Steps.skip w v)))
  let y := evalBlock noteFlags v
  have safe : safeBlock w noteFlags v := by simp [noteFlags,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,w0]; omega
  have ret := Steps.block _ safe
  have done := Steps.ifFalse (r := (121 : Fin 256)) (a := Machine.reportPair) (by change ¬0 < t 121; rw [show t 121=0 from off]; decide)
    hi (show bits (t 121) ≤ _ from off ▸ w0) (positive.seq (ret.seq (Steps.skip w y)))
  let z := y.update ctl 1
  have report : Steps w terminalReport m z 21 := head.seq (done.seq (Steps.skip w z))
  have status : z 25=0 ∧ z 3=0 := by simp [z,y,noteFlags,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 by rfl]
  have noUpdate := Steps.ifFalse (r := (3 : Fin 256)) (a := image.invoke .reportUpdate (image.part .candidate))
    (by change ¬0 < z 3; rw [status.2]; decide) hi (show bits (z 3) ≤ _ from status.2 ▸ w0) (Steps.skip w z)
  have all := Steps.ifTrue (r := (3 : Fin 256)) (b := .skip) (by change 0 < m 3; rw [active]; decide) hi
    (show bits (m 3) ≤ _ from active ▸ w1) (report.seq noUpdate)
  have flags := block_frame (D := {3,25}) noteFlags v (by decide)
  rw [show livePart image=Image.whenLive (.seq terminalReport (Image.whenLive (image.invoke .reportUpdate (image.part .candidate)))) from by simp [livePart,own.report]]
  exact ⟨_,all,(((f.union_trans g).union_trans flags).mono (by decide : _ ⊆ lightRegs)).update (by decide) 1 |>.update (by decide) 1,
    by simpa [Finsupp.update_apply,show ctl=256 by rfl] using status.1,
    by simpa [Finsupp.update_apply,show ctl=256 by rfl] using status.2⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
