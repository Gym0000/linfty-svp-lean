import LinftySVP.Layered.Impl.ReduceBasis.MVExactChunkLinksV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactDirectoryCopyV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

local macro "item_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))

theorem peek_uniform (ptr off z : ℕ) (r : R) (hp : 257<ptr) (hr : ConditionBank.slot r=r) :
    Rule (code (ConditionProgram.peek off r)) {155,r.val}
      [reg 151 ptr,field ptr off z] [reg r.val z] := by
  have loc : ((ptr : ℤ)+off).toNat=ptr+off := by omega
  have ne : ptr+off≠155 := by omega
  let os : Ops := [.const 155 off,.add 155 151 155,.load r 155]
  have txt : code (ConditionProgram.peek off r)=block os := by
    change block [.const 155 off,.add 155 151 155,.load (ConditionBank.slot r) 155]=_
    rw [hr]
  rw [txt]
  apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
  · intro a b h g
    simp [SlideMemory.Known,reg,field] at h g
    simp [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      operands,memoryAddresses,Finsupp.update_apply,h.1,h.2,g.1,g.2,loc,ne]
  · intro u h
    simp [SlideMemory.Known,reg,field] at h ⊢
    exact ⟨evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress]),
      by simp [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2,loc,ne]⟩

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply advance $t; (· item_reads); (· intro i h; simp at h ⊢; omega)))
theorem multiply_parent (fp dst a b x y : ℕ) (hf : 257<fp) :
    Rule (code (SlideWorkspace.mulSlot dst a b)) {152,153,155,fp+dst}
      [reg 14 fp,field fp a x,field fp b y] [field fp dst (x*y)] := by
  have act : Rule (op (.mul 152 152 153)) {152} [reg 152 x,reg 153 y] [reg 152 (x*y)] := by
    apply SlideSwitch.atom (det := by simp [Named.Op.lower])
    · intro m n h g
      simp [SlideMemory.Known,reg] at h g
      simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,h.2,g.1,g.2]
    · intro u h
      simp [SlideMemory.Known,reg] at h ⊢
      exact ⟨by simpa [Named.Op.lower,Op.eval,bank] using SameOutside.update_singleton u 152 (u 152*u 153),
        by simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2]⟩
  change Rule (seqs [readParent a 152,readParent b 153,op (.mul 152 152 153),writeParent dst 152]) _ _ _
  apply beginRule
  adv₂ (read_parent fp a x 152 hf)
  adv₂ (read_parent fp b y 153 hf)
  adv₂ act
  adv₂ (write_parent fp dst (x*y) 152 (by decide))
  exact finishRule (by item_reads)

def itemHeadParts : List Text := [SlideWorkspace.get 78 151,ConditionProgram.peek 0 230,
  ConditionProgram.peek 1 231,ConditionProgram.peek 2 232,SlideWorkspace.put 78 230,
  SlideWorkspace.put 65 231,SlideWorkspace.put 75 232,SlideWorkspace.mulSlot 71 74 75]
def itemHeadWrites (fp : ℕ) : Finset ℕ :=
  {151,152,153,155,230,231,232,fp+78,fp+65,fp+75,fp+71}
def headArgs (fp node next src n : ℕ) :=
  [reg 14 fp,field fp 78 node,field fp 74 5,field node 0 next,field node 1 src,field node 2 n]
def headOut (fp next src n : ℕ) := [field fp 78 next,field fp 65 src,field fp 75 n,field fp 71 (5*n)]

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold headArgs; item_reads); (· intro i h; simp [itemHeadWrites] at h ⊢; omega)))
theorem flatten_head_uniform (fp node next src n : ℕ) (hf : 257<fp) (hn : fp+96≤node) :
    PaidRule (code (seqs itemHeadParts)) (itemHeadWrites fp)
      (headArgs fp node next src n) (headOut fp next src n) 31 := by
  apply SlideStraightCost.paid (ok := rfl)
  change Rule (seqs [readParent 78 151,code (ConditionProgram.peek 0 230),code (ConditionProgram.peek 1 231),
    code (ConditionProgram.peek 2 232),writeParent 78 230,writeParent 65 231,writeParent 75 232,
    code (SlideWorkspace.mulSlot 71 74 75)]) _ _ _
  apply beginRule
  adv (read_parent fp 78 node 151 hf)
  adv (peek_uniform node 0 next 230 (by omega) rfl)
  adv (peek_uniform node 1 src 231 (by omega) rfl)
  adv (peek_uniform node 2 n 232 (by omega) rfl)
  adv (write_parent fp 78 next 230 (by decide))
  adv (write_parent fp 65 src 231 (by decide))
  adv (write_parent fp 75 n 232 (by decide))
  adv (multiply_parent fp 71 74 75 5 n hf)
  exact finishRule (by unfold headOut; item_reads)

def itemWrites (fp dst n : ℕ) :=
  itemHeadWrites fp ∪ copySlotWrites dst (5*n) ∪ {152,153,155,234,fp+77}
def itemArgs (fp node next src dst n : ℕ) := headArgs fp node next src n++[field fp 77 dst]
def itemOut (fp next dst n : ℕ) :=
  [reg 14 fp,field fp 74 5,field fp 78 next,field fp 77 (dst+5*n),reg 234 next]
def itemFee (n : ℕ) := 31+(9+SlideCopy.stepFee (5*n)+(10+(3+0)))

local macro "item_bounds" : tactic => `(tactic|
  (simp only [itemWrites,itemHeadWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,
    Port.reg,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,
    show ctl=256 from rfl] at * <;> omega))
local macro "item_record" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; item_bounds)
    | (intro i; change _+i.val∉_; have := i.isLt; item_bounds)))

set_option hygiene false in local macro "adv₃ " t:term : tactic =>
  `(tactic| (apply advancePaid $t; (· unfold headOut itemArgs headArgs; item_record); (· intro i h; item_bounds)))
/-- The original loop body copies every header word, advances the output
cursor by five words per occurrence and reloads the next physical link. -/
theorem flatten_item_uniform {n : ℕ} (x : Fin (5*n) → ℤ) (fp node next src dst : ℕ)
    (hf : 257<fp) (hn : fp+96≤node) (hs : fp+96 ≤ src) (he : src+5*n≤dst) :
    PaidRule (code ConditionProgram.flattenItem) (itemWrites fp dst n)
      (itemArgs fp node next src dst n++[⟨src,5*n,x⟩])
      (itemOut fp next dst n++[⟨dst,5*n,x⟩]) (itemFee n) := by
  let parts := itemHeadParts.map code
  have head : PaidRule (seqs parts) _ _ _ _ := flatten_head_uniform fp node next src n hf hn
  change PaidRule (SlideLink.before parts (.seq (code (SlideCopy.fromSlots 71 65 77))
    (seqs [code (SlideWorkspace.addSlot 77 77 71),readParent 78 234]))) _ _ _ _
  apply startPaid
  apply advancePaidList head
  · unfold itemArgs headArgs; item_record
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  apply advancePaid (copy_slots_uniform x fp 71 65 77 src dst hf (by omega) (by omega) (Or.inr he))
  · unfold headOut itemArgs headArgs; item_record
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  adv₃ (SlideStraightCost.paid (add_parent fp 77 77 71 dst (5*n) hf) (show _=some 10 from rfl))
  adv₃ (SlideStraightCost.paid (read_parent fp 78 next 234 hf) (show _=some 3 from rfl))
  exact finishPaid (by unfold itemOut itemArgs headOut headArgs; item_record)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
