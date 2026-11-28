import LinftySVP.Layered.Impl.ReduceBasis.MVExactParkV3
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFrameOpsV3
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterPayment

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

local macro "chunk_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp (config := {failIfUnchanged := false}) [show ctl=256 from rfl] <;> omega))

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply advance $t; (· chunk_reads); (· intro i h; simp at h ⊢; omega)))
theorem offset_parent (fp dst src v n : ℕ) (hp : 257<fp) :
    Rule (code (SlideWorkspace.offset dst src n)) {152,153,155,fp+dst}
      [reg 14 fp,field fp src v] [field fp dst (v+n)] := by
  let os : Ops := [.const 153 n,.add 152 152 153]
  have act : Rule (Layered.block os) {152,153} [reg 152 v] [reg 152 (v+n)] := by
    apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
    · intro a b h g
      simp [SlideMemory.Known,reg] at h g
      simp [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        operands,memoryAddresses,Finsupp.update_apply,h,g]
    · intro u h
      simp [SlideMemory.Known,reg] at h ⊢
      exact ⟨evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress]),
        by simp [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h]⟩
  change Rule (seqs [readParent src 152,Layered.block os,writeParent dst 152]) _ _ _
  apply beginRule
  adv₂ (read_parent fp src v 152 hp)
  adv₂ act
  adv₂ (write_parent fp dst (v+n) 152 (by decide))
  exact finishRule (by chunk_reads)

theorem field_to_heap (fp ptr off src val : ℕ) (hf : 257<fp) :
    Rule (code (ConditionProgram.fieldTo off src)) {152,155,ptr+off}
      [reg 14 fp,reg 151 ptr,field fp src val] [field ptr off val] := by
  change Rule (.seq (readParent src 152) (writePark off 152)) _ _ _
  apply beginRule
  adv₂ (read_parent fp src val 152 hf)
  apply SlideCount.retain (write_park ptr off 152 (val : ℤ) (by decide)) ?_ (fun _ _ _ _ out => out) |>.weaken
  · intro u h; exact Journal.read h (by change Journal.Reads _ [reg 151 ptr,reg 152 val]; chunk_reads)
  · intro _ h; exact h
  · intro i h; simp at h ⊢; omega

def closeWrites (fp node : ℕ) : Finset ℕ := {151,152,153,155,node+1,node+2,fp+58}

set_option hygiene false in local macro "adv₃ " t:term : tactic =>
  `(tactic| (apply advance $t; (· chunk_reads); (· intro i h; simp [closeWrites] at h ⊢; omega)))
/-- The two descriptor fields are committed to the chunk whose zero next
pointer was installed at opening. The ledger counts every occurrence. -/
theorem close_chunk_uniform (fp node dir old n : ℕ) (hf : 257<fp) (fresh : fp+96≤node) :
    PaidRule (code ConditionProgram.closeChunk) (closeWrites fp node)
      [reg 14 fp,field fp 59 node,field fp 76 dir,field fp 75 n,field fp 58 old]
      [field node 1 dir,field node 2 n,field fp 58 (old+n)] 25 := by
  apply SlideStraightCost.paid (ok := by rfl)
  change Rule (seqs [readParent 59 151,code (ConditionProgram.fieldTo 1 76),
    code (ConditionProgram.fieldTo 2 75),code (SlideWorkspace.addSlot 58 58 75)]) _ _ _
  apply beginRule
  adv₃ (read_parent fp 59 node 151 hf)
  adv₃ (field_to_heap fp node 1 76 dir hf)
  adv₃ (field_to_heap fp node 2 75 n hf)
  adv₃ (add_parent fp 58 58 75 old n hf)
  exact finishRule (by chunk_reads)

def linkWrites (fp last : ℕ) : Finset ℕ :=
  {152,155,ctl} ∪ (if last=0 then {fp+56} else {last})
def linkedFields (fp first last node : ℕ) :=
  field fp 56 (if last=0 then node else first) :: (if last=0 then [] else [field last 0 node])

private theorem link_choice (fp first last node : ℕ) (hf : 257<fp)
    (prior : last=0 ∨ fp+96≤last) :
    Rule (.ifPos 151 (code (ConditionProgram.fieldTo 0 59)) (code (SlideWorkspace.move 56 59)))
      (linkWrites fp last) [reg 14 fp,reg 151 last,field fp 56 first,field fp 59 node]
      (linkedFields fp first last node) := by
  let P := SlideMemory.Known [reg 14 fp,reg 151 last,field fp 56 first,field fp 59 node]
  have observed (u : Memory) (h : P u) : u 151=(last : ℤ) := (scalar_holds ..).mp h.2.1
  by_cases empty : last=0
  · subst last
    simp only [linkedFields,if_pos rfl]
    apply Fragment.no (x := (0:ℤ)) (by decide) observed (by simp [linkWrites])
    · intro u h
      simpa [SlideMemory.Known,field,Finsupp.update_apply,show fp+56≠ctl by change fp+56≠256; omega] using h
    · apply SlideCount.retain (move_parent fp 56 59 node hf) ?_ (fun _ _ _ _ out => out) |>.weaken
      · intro u h; exact ⟨h.1,h.2.2.2.1,trivial⟩
      · intro _ h; exact h
      · intro i h; simp [linkWrites] at h ⊢; omega
  · have hi : fp+96≤last := prior.resolve_left empty
    simp only [linkedFields,if_neg empty]
    apply Fragment.yes (x := (last:ℤ)) (by omega) observed
    apply SlideCount.retain ((field_to_heap fp last 0 59 node hf).weaken (P' := P)
      (fun _ h => ⟨h.1,h.2.1,h.2.2.2.1,trivial⟩) (fun _ => id)) ?_
    · intro u v h fr out
      refine ⟨(scalar_holds ..).mpr ((fr _ (by simp; omega)).trans ((scalar_holds ..).mp h.2.2.1)),out⟩
    · intro i h; simp [linkWrites,empty] at h ⊢; omega

def openWrites (fp last node : ℕ) : Finset ℕ :=
  {151,152,153,155,fp+11,fp+57,fp+59,node} ∪ linkWrites fp last

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· chunk_reads); (· intro i h; simp [openWrites] at h ⊢; omega)))
theorem open_chunk_uniform (fp first last node : ℕ) (hf : 257<fp) (fresh : fp+96≤node)
    (prior : last=0 ∨ fp+96≤last ∧ last<node) :
    PaidRule (code ConditionProgram.openChunk) (openWrites fp last node)
      [reg 14 fp,field fp 11 node,field fp 40 0,field fp 56 first,field fp 57 last]
      ([field fp 59 node,field fp 11 (node+3),field node 0 0,field fp 57 node]++
        linkedFields fp first last node) 41 := by
  apply SlideStraightCost.paid (ok := by rfl)
  change Rule (seqs [code (SlideWorkspace.move 59 11),code (SlideWorkspace.offset 11 11 3),
    readParent 59 151,readParent 40 152,writePark 0 152,readParent 57 151,
    .ifPos 151 (code (ConditionProgram.fieldTo 0 59)) (code (SlideWorkspace.move 56 59)),
    code (SlideWorkspace.move 57 59)]) _ _ _
  apply beginRule
  adv (move_parent fp 59 11 node hf)
  adv (offset_parent fp 11 11 node 3 hf)
  adv (read_parent fp 59 node 151 hf)
  adv (read_parent fp 40 0 152 hf)
  have nullLink : Rule (writePark 0 152) {155,node+0} [reg 151 node,reg 152 0] [field node 0 0] :=
    write_park node 0 152 (0:ℤ) (by decide)
  apply advance nullLink
  · change Journal.Reads _ [reg 151 node,reg 152 0]; chunk_reads
  · intro i h; simp [openWrites] at h ⊢; omega
  adv (read_parent fp 57 last 151 hf)
  apply advance (link_choice fp first last node hf (prior.imp_right And.left))
  · chunk_reads
  · exact Finset.subset_union_right
  apply advance (move_parent fp 57 59 node hf)
  · slide_read_sources
    all_goals apply (park_scalar ..).mpr <;> by_cases empty : last=0 <;> simp [linkWrites,empty,show ctl=256 from rfl] <;> omega
  · intro i h; simp [openWrites] at h ⊢; omega
  by_cases empty : last=0
  all_goals simp only [linkedFields,empty,if_true,if_false,List.cons_append,List.nil_append]
  all_goals apply finishRule
  all_goals slide_read_sources
  all_goals apply (park_scalar ..).mpr <;> simp [linkWrites,empty,show ctl=256 from rfl] <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
