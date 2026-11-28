import LinftySVP.Layered.Impl.Terminal.NextGate

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Directory Search.Terminal

variable {w : Window} {n L R : ℕ}
def chooseNext : Text := .ifPos 121 (Machine.seqs [block resumeOps,Machine.seek])
  (.ifPos 120 (.seq Machine.startRows Machine.seek) Machine.beginGroup)

theorem choose_success (d : GroupView w n L R) (T : ℕ) (report : Bool) {m : Memory} {i k fee dst : ℕ} {xs : List Radix.Record}
    (view : Heap d m) (suffix : Remainder d fee dst xs m) (restored : Bootstrap.Restored d.tables.spill m)
    (phase : m 120=(if report then 2 else 1)) (flag : m 121=(if report then 1 else 0))
    (lcap : d.lefts.length ≤ T) (rcap : R ≤ T) (tcap : xs.length ≤ T)
    (resume : report=true → i ≤ d.lefts.length ∧ k+1 ≤ d.maxRank ∧ m (d.tables.spill+24)=((d.first+i : ℕ):ℤ) ∧
      m (d.tables.spill+25)=(d.position k : ℤ)) :
    ∃ u j, FuelPath chooseNext m u j ∧ j ≤ seekFuel n T+20 ∧ Scheduled d fee dst xs m u := by
  have low := d.tables.low
  cases report with
  | false =>
    obtain ⟨v,start,f,row,pos⟩ := start_positions view restored
    obtain ⟨u,j,body,b,out⟩ := after_positions d T view suffix restored start.realize f (i := 0) (k := 0)
      (Nat.zero_le _) (Nat.zero_le _) lcap rcap tcap (by simpa only [Nat.add_zero] using row) pos
    have o : 0 < m 120 := by change m 120=1 at phase; omega
    have first := body.yes (r := (120 : Fin 256)) (no := Machine.beginGroup) o
    have both := first.negative (r := (121 : Fin 256)) (a := Machine.seqs [block resumeOps,Machine.seek])
      (by change ¬0 < m 121; simp at flag; omega)
    exact ⟨_,_,both,by omega,out.control⟩
  | true =>
    obtain ⟨ix,kb,row,pos⟩ := resume rfl
    obtain ⟨step,f,rank⟩ := resume_positions restored ix kb pos
    have pre : FuelPath (block resumeOps) m _ 7 := ⟨w,step⟩
    have fr : SameOutside (NoPairs.setupWrites d.tables.spill) m _ := f.mono (by
      intro j hj; simp only [skipWrites,NoPairs.setupWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hj ⊢; tauto)
    have saved := (f (d.tables.spill+24) (by simp [skipWrites]; omega)).trans row
    obtain ⟨u,j,body,b,out⟩ := after_positions d T view suffix restored pre fr ix kb lcap rcap tcap saved rank
    have first := body.append_skip.yes (r := (121 : Fin 256)) (no := .ifPos 120 (.seq Machine.startRows Machine.seek) Machine.beginGroup)
      (by change 0 < m 121; simp at flag; omega)
    exact ⟨u,_,first,by omega,out⟩

theorem success_next (d : GroupView w n L R) (T : ℕ) (report : Bool) {m : Memory} {i k fee dst len : ℕ} {xs : List Radix.Record}
    (page : Heap d m) (suffix : Remainder d fee dst xs m) (base : m 0=w.ptr) (head : m w.ptr=(len : ℤ))
    (loc : d.tables.spill=w.ptr+len+1) (success : m 25=0) (phase : m (d.tables.spill+4)=(if report then 2 else 1))
    (lcap : d.lefts.length ≤ T) (rcap : R ≤ T) (tcap : xs.length ≤ T)
    (resume : report=true → i ≤ d.lefts.length ∧ k+1 ≤ d.maxRank ∧ m (d.tables.spill+24)=((d.first+i : ℕ):ℤ) ∧
      m (d.tables.spill+25)=(d.position k : ℤ)) :
    ∃ u j, FuelPath terminalNext m u j ∧ j ≤ seekFuel n T+36 ∧ Scheduled d fee dst xs m u := by
  let sp := d.tables.spill
  have low : 257 < sp := d.tables.low
  have room := d.tables.room.1
  let t := evalBlock Machine.stopTest m
  have start := raw_block Machine.stopTest m (by decide)
  have f := block_frame (D := {8,120}) Machine.stopTest m (by decide)
  have off : t 120=0 := by simp [t,Machine.stopTest,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,success]
  let ph : ℕ := if report then 2 else 1
  have read : t (w.ptr+len+1+4)=(ph : ℤ) := by
    rw [← loc,f _ (by simp; omega),phase]; cases report <;> rfl
  obtain ⟨prefix_,g,R,mode,flag⟩ := next_gate ((f 0 (by decide)).trans base) ((f _ (by have := w.above; simp; omega)).trans head)
    read (by cases report <;> decide) (by omega)
  let v := evalBlock Report.testOps t
  have fg := f.union_trans g
  have stable (j : ℕ) (lo : d.tables.spill ≤ j) : v j=m j := fg j (by simp [phaseRegs]; omega)
  have newPage := page.keep (fun j lo _ _ => stable j lo)
  have rest := suffix.heap_keep stable
  have r' : Bootstrap.Restored d.tables.spill v := loc.symm ▸ R
  have positive : v 120=(if report then 2 else 1) := by cases report <;> exact mode
  have active : v 121=(if report then 1 else 0) := by cases report <;> simpa [ph] using flag
  obtain ⟨u,j,path,b,out⟩ := choose_success d T report newPage rest r' positive active lcap rcap tcap (fun y => by
    obtain ⟨ix,kb,old,pos⟩ := resume y
    exact ⟨ix,kb,(stable _ (by omega)).trans old,(stable _ (by omega)).trans pos⟩)
  have tail := (show FuelPath (block Report.testOps) t v 11 from ⟨w,prefix_⟩).seq (path.seq (show FuelPath .skip u u 0 from ⟨w,Steps.skip w u⟩))
  have finish := tail.negative (r := (120 : Fin 256)) (a := Machine.set 4 0) (by change ¬0 < t 120; omega)
  have regs : ({8,120}:Finset ℕ) ∪ phaseRegs ⊆ navRegs := by decide
  exact ⟨_,_,(show FuelPath (block Machine.stopTest) m t 2 from start.realize).seq finish,by change 2+(1+(11+(j+0))+2) ≤ _; omega,
    (out.prepend (fg.mono (regs.trans Finset.subset_union_left))).control⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
