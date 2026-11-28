import LinftySVP.Layered.Impl.ReduceBasis.MVExactParkV3
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFrameOpsV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

private theorem peak_test (old fresh : ℕ) :
    Rule (op (.sub 153 217 152)) {153} [reg 217 fresh,reg 152 old]
      [scalar 153 ((fresh : ℤ)-old)] := by
  apply SlideSwitch.atom (det := by simp [Named.Op.lower])
  · intro u v a b
    simp [SlideMemory.Known,reg] at a b
    simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,a.1,a.2,b.1,b.2]
  · intro u h
    simp [SlideMemory.Known,reg] at h
    exact ⟨by simpa [Named.Op.lower,bank,Op.eval] using
      SameOutside.update_singleton u 153 (u 217-u 152),
      (scalar_holds ..).mpr (by simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2]),trivial⟩

private theorem collect_choice (fp old fresh : ℕ) (hp : 257<fp) :
    Rule (.ifPos 153 (writeParent 13 217) .skip) {155,fp+13,ctl}
      [reg 14 fp,reg 217 fresh,scalar 153 ((fresh : ℤ)-old),field fp 13 old]
      [field fp 13 (max old fresh)] := by
  let P := Known [reg 14 fp,reg 217 fresh,scalar 153 ((fresh : ℤ)-old),field fp 13 old]
  let Q := Known [field fp 13 (max old fresh)]
  have guard (u : Memory) (h : P u) : u 153=(fresh : ℤ)-old := by
    simpa [P,SlideMemory.Known,reg,field] using h.2.2.1
  by_cases lt : old<fresh
  · apply Fragment.yes (x := (fresh : ℤ)-old) (by omega) guard
    have base := write_parent fp 13 fresh 217 (by decide)
    apply SlideCount.retain (base.weaken (P' := P) (fun u h => ⟨h.1,h.2.1,trivial⟩) (fun _ => id))
      (by intro q h; simp at h ⊢; tauto)
    intro u v h fr out
    simpa [max_eq_right (Nat.le_of_lt lt)] using out
  · apply Fragment.no (x := (fresh : ℤ)-old) (by omega) guard (by simp)
    · intro u h
      simp [Q,SlideMemory.Known,field] at h ⊢
      simpa [Finsupp.update_apply,show fp+13≠ctl by change fp+13≠256; omega] using h
    · exact (SlideSwitch.skip _ P).weaken (fun _ => id) (fun u h => by
        simpa [P,Q,SlideMemory.Known,field,max_eq_left (by omega : fresh≤old)] using h.2.2.2)

def collectWrites (fp : ℕ) : Finset ℕ := {152,153,155,ctl,fp+12,fp+13}
local macro "receive_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp (config := {failIfUnchanged := false}) [collectWrites,show ctl=256 from rfl] <;> omega))
local macro "receive_sub" : tactic => `(tactic|
  (intro q h; simp [collectWrites] at h ⊢; tauto))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· receive_reads); (· receive_sub)))
theorem collect_uniform (fp old peak fresh newPeak : ℕ) (hp : 257<fp) :
    Rule (code (SlideWorkspace.collect 12 13)) (collectWrites fp)
      [reg 14 fp,field fp 12 old,field fp 13 peak,reg 216 fresh,reg 217 newPeak]
      [field fp 12 (old+fresh),field fp 13 (max peak newPeak)] := by
  change Rule (seqs [readParent 12 152,op (.add 152 152 216),writeParent 12 152,
    readParent 13 152,op (.sub 153 217 152),.ifPos 153 (writeParent 13 217) .skip]) _ _ _
  apply beginRule
  adv (read_parent fp 12 old 152 hp)
  adv (addReg 152 152 216 old fresh)
  adv (write_parent fp 12 (old+fresh) 152 (by decide))
  adv (read_parent fp 13 peak 152 hp)
  adv (peak_test peak newPeak)
  adv (collect_choice fp peak newPeak hp)
  exact finishRule (by receive_reads)

def receiveAfterParts : List Text := [SlideWorkspace.put 21 230,SlideWorkspace.put 75 232,
  SlideWorkspace.collect 12 13,SlideWorkspace.move 76 65,SlideWorkspace.move 11 67]
def receiveWrites (fp : ℕ) : Finset ℕ := {152,153,155,ctl,fp+21,fp+75,fp+12,fp+13,fp+76,fp+11}
def parentReturnFields (fp old peak dir work : ℕ) :=
  [field fp 12 old,field fp 13 peak,field fp 65 dir,field fp 67 work]
def receivedParent (fp old peak fresh newPeak ans count dir work : ℕ) :=
  [field fp 21 ans,field fp 75 count,field fp 12 (old+fresh),field fp 13 (max peak newPeak),
    field fp 76 dir,field fp 11 work]

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold parentReturnFields; receive_reads); (· intro q h; simp [receiveWrites] at h ⊢; tauto)))
private theorem receive_after (fp old peak fresh newPeak ans count dir work : ℕ) (hp : 257<fp) :
    Paid (code (seqs receiveAfterParts)) (receiveWrites fp)
      (Known ([reg 14 fp,reg 216 fresh,reg 217 newPeak,reg 230 ans,reg 232 count]++parentReturnFields fp old peak dir work))
      (Known (receivedParent fp old peak fresh newPeak ans count dir work)) 33 := by
  apply SlideStraightCost.paid (ok := by rfl)
  change Rule (seqs [writeParent 21 230,writeParent 75 232,code (SlideWorkspace.collect 12 13),
    code (SlideWorkspace.move 76 65),code (SlideWorkspace.move 11 67)]) _ _ _
  apply beginRule
  adv₂ (write_parent fp 21 ans 230 (by decide))
  adv₂ (write_parent fp 75 count 232 (by decide))
  apply advance (collect_uniform fp old peak fresh newPeak hp)
  · unfold parentReturnFields; receive_reads
  · intro q h; simp [receiveWrites,collectWrites] at h ⊢; tauto
  adv₂ (move_parent fp 76 65 dir hp)
  adv₂ (move_parent fp 11 67 work hp)
  exact finishRule (by unfold receivedParent; receive_reads)

private theorem receive_bank_seqs (xs : List Text) : code (seqs xs)=seqs (xs.map code) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Named.Stmt.seq (code x) (code (seqs xs))=Named.Stmt.seq (code x) (seqs (xs.map code))
    rw [ih]

private theorem receive_regroup : Grid.Link.Equiv
    (.seq receiveReadRestore (code (seqs receiveAfterParts))) (code ConditionProgram.receiveChild) := by
  intro pc
  rw [ConditionBank.receive_restore_parts]
  simp only [receiveReadRestore,receive_bank_seqs]
  simp only [receiveHeadParts,receiveAfterParts,ConditionBank.restoreParts,List.map_append,List.map_cons,
    List.map_nil,seqs,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
    Grid.Link.fragment_seq,Grid.Link.size_seq,Grid.Link.fragment_skip,Grid.Link.size_skip,
    List.append_nil,List.append_assoc,Nat.add_zero,Nat.add_assoc]
  rfl

/-- The whole installed receiver, including restoration, answer/count stores,
same-call ledger collection, directory publication and persistent child cursor. -/
theorem receive_uniform (parent p old peak fresh newPeak ans count dir work : ℕ)
    (saved : Fin 7 → ℤ) (hf : 257<parent) (hp : 257<p) (parentValue : saved 0=(parent : ℤ)) :
    Paid (code ConditionProgram.receiveChild)
      (receiveHeadWrites ∪ restoreWrites ∪ receiveWrites parent)
      (fun u => ChildFields (p+7) fresh newPeak ans count u ∧ ParkedControls p saved u ∧
        Known (parentReturnFields parent old peak dir work) u)
      (fun v => Controls saved v ∧
        Known (receivedParent parent old peak fresh newPeak ans count dir work) v) 66 := by
  obtain ⟨a,first⟩ := receive_restore_uniform p fresh newPeak ans count saved hp
  obtain ⟨b,last⟩ := receive_after parent old peak fresh newPeak ans count dir work hf
  refine ⟨a.join b,fun w fit u pre => ?_⟩
  obtain ⟨af,bf⟩ := Budget.fits_join.mp fit
  obtain ⟨v,i,si,pi,fr,controls,received⟩ := first w af u ⟨pre.1,pre.2.1⟩
  have inputs : Known (parentReturnFields parent old peak dir work) v :=
    transport (by
      simp only [parentReturnFields,safe_cons,safe_nil,and_true]
      repeat' constructor
      all_goals apply (park_scalar ..).mpr; simp [receiveHeadWrites,restoreWrites]; omega) fr pre.2.2
  have regs : Known [reg 14 parent,reg 216 fresh,reg 217 newPeak,reg 230 ans,reg 232 count] v := by
    simp only [known_cons,known_nil,and_true,reg,scalar_holds]
    exact ⟨(controls 0).trans parentValue,received⟩
  obtain ⟨z,j,sj,pj,fz,out⟩ := last w bf v ((known_append _ _ _).mpr ⟨regs,inputs⟩)
  refine ⟨z,_,Grid.Link.steps receive_regroup (si.seq sj),by omega,
    (fr.mono Finset.subset_union_left).trans (fz.mono Finset.subset_union_right),?_,out⟩
  intro k
  have small : ConditionBank.number (3+k.val)≤24 := by fin_cases k <;> decide
  exact (fz _ (by simp [receiveWrites,show ctl=256 from rfl]; omega)).trans (controls k)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
