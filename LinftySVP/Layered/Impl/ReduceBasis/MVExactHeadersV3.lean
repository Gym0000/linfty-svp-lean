import LinftySVP.Layered.Impl.ReduceBasis.MVExactUniformTailV3
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionHistoryCost
import LinftySVP.Layered.Impl.ReduceBasis.SlideMemoryReads

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open SlideInstall (Data)
open SlideWire (word changeGrid)
open SlideMemory

/-- The actual suffix of exactInputs after allocation, multiplication and
the original-basis width pass. All indirect loads use the physical parent 14. -/
def exactHeaderParts : List Text := [SlideWorkspace.get 79 215,SlideWorkspace.get 10 194,
  SlideWorkspace.get 76 249,SlideWorkspace.get 58 250,SlideWorkspace.get 0 160,
  SlideWorkspace.get 1 161,op (.add 162 161 161),SlideWorkspace.get 18 164,
  SlideWorkspace.get 11 168,SlideWorkspace.get 12 216,SlideWorkspace.get 13 217]

def exactHeaderWrites : Finset ℕ := {155,160,161,162,164,168,194,215,216,217,249,250}

structure HeaderStored {m d} (B : Mat m d) (s : Run (Change d))
    (parent c up fp dir : ℕ) (u : Memory) : Prop where
  parentPtr : u 14=(parent : ℤ)
  originalWidth : u (parent+79)=(width B : ℤ)
  changePtr : u (parent+10)=(up : ℤ)
  directory : u (parent+76)=(dir : ℤ)
  count : u (parent+58)=(s.calls.length : ℤ)
  rows : u parent=(m : ℤ)
  dim : u (parent+1)=(d : ℤ)
  transformedPtr : u (parent+18)=(c : ℤ)
  cursor : u (parent+11)=(fp : ℤ)
  ops : u (parent+12)=(s.localOps : ℤ)
  peak : u (parent+13)=(s.peak : ℤ)

structure HeaderLoaded {m d} (B : Mat m d) (s : Run (Change d))
    (c up fp dir : ℕ) (u : Memory) : Prop where
  rows : u 160=(m : ℤ)
  dim : u 161=(d : ℤ)
  stride : u 162=((2*d : ℕ) : ℤ)
  source : u 164=(c : ℤ)
  framePtr : u 168=(fp : ℤ)
  changePtr : u 194=(up : ℤ)
  widthB : u 215=(width B : ℤ)
  ops : u 216=(s.localOps : ℤ)
  peak : u 217=(s.peak : ℤ)
  descPtr : u 249=(dir : ℤ)
  length : u 250=(s.calls.length : ℤ)

def readParent (i : ℕ) (r : R) : Text := block [.const 155 i,.add 155 14 155,.load r 155]

theorem write_register_offset (p i : ℕ) (base r : R) (z : ℤ) (nb : base.val≠155) (nr : r.val≠155) :
    Rule (block [.const 155 i,.add 155 base 155,.store 155 r]) {155,p+i}
      [reg base.val p,scalar r.val z] [scalar (p+i) z] := by
  have loc : ((p : ℤ)+i).toNat=p+i := by omega
  have run : Fragment (block [.const 155 i,.add 155 base 155,.store 155 r]) {155,p+i}
      (fun u => u base.val=(p : ℤ) ∧ u r.val=z) (fun v => v (p+i)=z) := by
    apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
    · intro u v a b
      simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,a.1,b.1,a.2,b.2,loc,nb,nr]
    · intro u h
      exact ⟨evalBlock_frame (by
        simp [writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.1,loc,nb]),
        by simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2,loc,nb,nr]⟩
  exact run.weaken (fun _ h => by simpa only [known_cons,known_nil,and_true,reg,scalar_holds] using h)
    (fun _ h => by simpa only [known_cons,known_nil,and_true,scalar_holds] using h)

theorem read_parent (fp i z : ℕ) (r : R) (hp : 257<fp) :
    Rule (readParent i r) {155,r.val} [reg 14 fp,field fp i z] [reg r.val z] := by
  have loc : ((fp : ℤ)+i).toNat=fp+i := by omega
  have ne : fp+i≠155 := by omega
  have run : Fragment (readParent i r) {155,r.val}
      (fun u => u 14=(fp : ℤ) ∧ u (fp+i)=(z : ℤ)) (fun v => v r.val=(z : ℤ)) := by
    apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
    · intro u v a b
      simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,a.1,b.1,a.2,b.2,loc,ne]
    · intro u h
      exact ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress]),
        by simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2,loc,ne]⟩
  exact run.weaken (fun u h => by
    simpa only [known_cons,known_nil,and_true,reg,field,scalar_holds] using h)
    (fun v h => by simpa only [known_cons,known_nil,and_true,reg,scalar_holds] using h)

local macro "header_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· header_reads); (· decide)))
private theorem header_rule {m d} (B : Mat m d) (s : Run (Change d))
    (parent c up fp dir : ℕ) (hp : 257<parent) :
    Rule (ConditionBank.code (seqs exactHeaderParts)) exactHeaderWrites
      [reg 14 parent,field parent 79 (width B),field parent 10 up,field parent 76 dir,
        field parent 58 s.calls.length,field parent 0 m,field parent 1 d,field parent 18 c,
        field parent 11 fp,field parent 12 s.localOps,field parent 13 s.peak]
      [reg 160 m,reg 161 d,reg 162 (d+d),reg 164 c,reg 168 fp,reg 194 up,
        reg 215 (width B),reg 216 s.localOps,reg 217 s.peak,reg 249 dir,reg 250 s.calls.length] := by
  change Rule (seqs [readParent 79 215,readParent 10 194,readParent 76 249,readParent 58 250,
    readParent 0 160,readParent 1 161,op (.add 162 161 161),readParent 18 164,
    readParent 11 168,readParent 12 216,readParent 13 217]) _ _ _
  apply beginRule
  adv (read_parent parent 79 (width B) 215 hp)
  adv (read_parent parent 10 up 194 hp)
  adv (read_parent parent 76 dir 249 hp)
  adv (read_parent parent 58 s.calls.length 250 hp)
  adv (read_parent parent 0 m 160 hp)
  adv (read_parent parent 1 d 161 hp)
  adv (addReg 162 161 161 d d)
  adv (read_parent parent 18 c 164 hp)
  adv (read_parent parent 11 fp 168 hp)
  adv (read_parent parent 12 s.localOps 216 hp)
  adv (read_parent parent 13 s.peak 217 hp)
  exact finishRule (by header_reads)

theorem header_uniform {m d} (B : Mat m d) (s : Run (Change d))
    (parent c up fp dir : ℕ) (hp : 257<parent) :
    Paid (ConditionBank.code (seqs exactHeaderParts)) exactHeaderWrites
      (HeaderStored B s parent c up fp dir) (HeaderLoaded B s c up fp dir) 31 := by
  apply SlideStraightCost.paid (ok := by rfl)
  apply (header_rule B s parent c up fp dir hp).weaken
  · intro u h
    simpa only [known_cons,known_nil,and_true,reg,field,scalar_holds,Nat.add_zero] using
      And.intro h.parentPtr ⟨h.originalWidth,h.changePtr,h.directory,h.count,h.rows,h.dim,
        h.transformedPtr,h.cursor,h.ops,h.peak⟩
  · intro v h
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
    exact ⟨h.1,h.2.1,by simpa only [two_mul] using h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
      h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2⟩

private theorem history_ops {fp dir qs u} (h : DirectoryBelow fp dir qs u) :
    ∀ i : Fin qs.length, u (dir+5*i.val+4)=(qs[i].ops : ℤ) := by
  intro i
  obtain ⟨bp,zp,_,_,_,_,_,_,head,_,_⟩ := h i
  exact head.2.2.2.2

/-- All fields and durable payloads survive the actual history-summing loop.
The published work is the same run's localOps plus every query occurrence. -/
theorem header_work {m d} (B : Mat m d) (s : Run (Change d)) (c up fp dir : ℕ)
    (hc : 257<c) (hu : 257<up) (hd : 257<dir) :
    Paid ConditionProgram.workCode Face.bankArea
      (fun u => HeaderLoaded B s c up fp dir u ∧
        Data (word (applyChange B s.out)) c u ∧ Data (word (changeGrid s.out)) up u ∧
        DirectoryBelow fp dir s.calls u)
      (fun v => Mapped.Input B s c up fp dir s.calls.length v ∧
        DirectoryBelow fp dir s.calls v) (7+13*s.calls.length) := by
  obtain ⟨b,run⟩ := ConditionProgram.sumHistory dir s.localOps (s.calls.map Query.ops) hd
  refine ⟨b,fun w fit u pre => ?_⟩
  have directory : ConditionProgram.Directory dir (s.calls.map Query.ops) u := by
    refine ⟨pre.1.descPtr,by simpa using pre.1.length,?_⟩
    intro i
    simpa using history_ops pre.2.2.2 ⟨i.val,by simpa using i.isLt⟩
  obtain ⟨v,k,st,paid,fr,total⟩ := run w fit u ⟨directory,pre.1.ops⟩
  have free (i : ℕ) (hi : 257 < i) : i∉ConditionProgram.sumWrites := by
    simp [ConditionProgram.sumWrites,show ctl=256 from rfl]; omega
  refine ⟨v,k,st,by simpa using paid,fr.mono (by decide),?_,pre.2.2.2.keep fr (fun _ lo _ => free _ lo)⟩
  refine ⟨(fr _ (by decide)).trans pre.1.rows,(fr _ (by decide)).trans pre.1.dim,
    (fr _ (by decide)).trans pre.1.stride,(fr _ (by decide)).trans pre.1.source,
    (fr _ (by decide)).trans pre.1.framePtr,(fr _ (by decide)).trans pre.1.changePtr,
    (fr _ (by decide)).trans pre.1.widthB,
    ⟨(fr _ (by decide)).trans pre.1.ops,(fr _ (by decide)).trans pre.1.peak⟩,total,
    (fr _ (by decide)).trans pre.1.descPtr,(fr _ (by decide)).trans pre.1.length,?_,?_⟩
  · intro i; exact (fr _ (free _ (by omega))).trans (pre.2.1 i)
  · intro i; exact (fr _ (free _ (by omega))).trans (pre.2.2.1 i)

def exactFinish : Text := .seq (ConditionBank.code (seqs exactHeaderParts)) ConditionProgram.workCode

/-- Complete uniform physical header installation and the same-run work
word. Matrix generation and its width pass precede this fragment. -/
theorem exact_finish_uniform {m d} (B : Mat m d) (s : Run (Change d))
    (parent c up fp dir : ℕ) (hp : 257<parent) (hc : 257<c) (hu : 257<up) (hd : 257<dir) :
    Paid exactFinish Face.bankArea
      (fun u => HeaderStored B s parent c up fp dir u ∧
        Data (word (applyChange B s.out)) c u ∧ Data (word (changeGrid s.out)) up u ∧
        DirectoryBelow fp dir s.calls u)
      (fun v => Mapped.Input B s c up fp dir s.calls.length v ∧
        DirectoryBelow fp dir s.calls v) (38+13*s.calls.length) := by
  obtain ⟨a,head⟩ := header_uniform B s parent c up fp dir hp
  obtain ⟨b,sum⟩ := header_work B s c up fp dir hc hu hd
  refine ⟨a.join b,fun w fit u pre => ?_⟩
  obtain ⟨af,bf⟩ := Budget.fits_join.mp fit
  obtain ⟨v,i,first,pi,fr,loaded⟩ := head w af u pre.1
  have free (q : ℕ) (hi : 257 < q) : q∉exactHeaderWrites := by
    simp [exactHeaderWrites]; omega
  have basis : Data (word (applyChange B s.out)) c v :=
    fun j => (fr _ (free _ (by omega))).trans (pre.2.1 j)
  have change : Data (word (changeGrid s.out)) up v :=
    fun j => (fr _ (free _ (by omega))).trans (pre.2.2.1 j)
  obtain ⟨z,j,last,pj,fz,out⟩ := sum w bf v ⟨loaded,basis,change,(pre.2.2.2.keep fr (fun _ lo _ => free _ lo))⟩
  exact ⟨z,_,first.seq last,by omega,
    (fr.mono (by decide : exactHeaderWrites⊆Face.bankArea)).trans fz,out⟩

def exactInputFront : Text := seqs [SlideCalls.matrix 18 SlideCalls.rows SlideCalls.rank,
  SlideMatrices.applyChange SlideCalls.rows SlideCalls.rank SlideCalls.B SlideCalls.output 18,
  SlideWorkspace.basisWidth SlideCalls.rows SlideCalls.rank SlideCalls.B 79]

private theorem bank_seqs (xs : List Text) :
    ConditionBank.code (seqs xs)=seqs (xs.map ConditionBank.code) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Named.Stmt.seq (ConditionBank.code x) (ConditionBank.code (seqs xs)) =
      Named.Stmt.seq (ConditionBank.code x) (seqs (xs.map ConditionBank.code))
    rw [ih]

/-- Splitting off the verified header does not change the placed source. -/
theorem exact_inputs_regroup : Grid.Link.Equiv
    (.seq (ConditionBank.code exactInputFront) exactFinish)
    (ConditionBank.code ConditionProgram.exactInputs) := by
  intro pc
  simp only [exactInputFront,exactFinish,ConditionProgram.exactInputs,bank_seqs]
  simp only [exactHeaderParts,List.map_cons,List.map_nil,(rfl),seqs,List.foldr_cons,List.foldr_nil,
    Grid.Link.fragment_seq,Grid.Link.size_seq,Grid.Link.fragment_skip,Grid.Link.size_skip,
    List.append_nil,List.append_assoc,Nat.add_zero,Nat.add_assoc]
  rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
