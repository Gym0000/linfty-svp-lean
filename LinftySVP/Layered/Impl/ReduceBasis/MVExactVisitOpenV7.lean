import LinftySVP.Layered.Impl.ReduceBasis.MVExactGluePlanes
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitCommitV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private link_choice from LinftySVP.Layered.Impl.ReduceBasis.MVExactChunkLinksV4
open private field_to_heap_in write_park_in from LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitCommitV6

theorem visitOffsetIn (w : Window) (fp dst src x n : ℕ) (hf : 257<fp) (ss : fp+src<w.hi)
    (sd : fp+dst<w.hi) (endAt : x+n<w.hi) :
    Top.PRule w (code (SlideWorkspace.offset dst src n)) {152,153,155,fp+dst}
      [reg 14 fp,field fp src x] [field fp dst (x+n)] 8 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (offset_parent fp dst src x n hf) rfl)
  intro u h
  let os : Ops := [.const 155 src,.add 155 14 155,.load 152 155,.const 153 n,.add 152 152 153,
    .const 155 dst,.add 155 14 155,.store 155 152]
  have loc (i : ℕ) : ((fp:ℤ)+i).toNat=fp+i := by omega
  apply glueLinear (os := os) rfl
  simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
    Finsupp.update_apply,((scalar_holds ..).mp h.1),((scalar_holds ..).mp h.2.1),loc,show fp+src≠155 by omega]
  window_close

private theorem visitLinkIn (w : Window) (fp first last node : ℕ) (hf : 257<fp)
    (fresh : fp+96≤node) (nh : node<w.hi) (prior : last=0 ∨ fp+96≤last ∧ last<node) :
    Top.PRule w (.ifPos 151 (code (ConditionProgram.fieldTo 0 59)) (code (SlideWorkspace.move 56 59)))
      (linkWrites fp last) [reg 14 fp,reg 151 last,field fp 56 first,field fp 59 node]
      (linkedFields fp first last node) 9 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (link_choice fp first last node hf (prior.imp_right And.left)) rfl)
  intro u h
  have ptr : u 151=(last:ℤ) := (scalar_holds ..).mp h.2.1
  have high : ctl<w.hi := by change 256<w.hi; omega
  have width : bits (u 151)≤(w.env 0).width := ptr ▸ Top.bitsBelow (by omega)
  by_cases empty : last=0
  · obtain ⟨v,k,st,_,_,_⟩ := glueMove w fp 56 59 node hf (by omega) (by omega) (Top.abBelow nh) u
      ⟨h.1,h.2.2.2.1,trivial⟩
    exact ⟨_,_,Steps.ifFalse (r := (151:R)) (by change ¬0<u 151; omega) high width st⟩
  · obtain ⟨v,k,st,_,_,_⟩ := field_to_heap_in w fp last 0 59 node hf (by omega) (by omega)
      (by omega) nh u ⟨h.1,h.2.1,h.2.2.2.1,trivial⟩
    exact ⟨_,_,Steps.ifTrue (r := (151:R)) (by change 0<u 151; omega) high width st⟩

local macro "open_reads" ls:term : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;>
    by_cases h : $ls=0 <;> simp [linkWrites,h,show ctl=256 from rfl] <;> omega))
local macro "open_sub" : tactic => `(tactic|
  (intro i hi; simp [openWrites,linkWrites,show ctl=256 from rfl] at hi ⊢ <;> omega))

set_option hygiene false in local macro "adv " t:term : tactic => `(tactic| (apply Top.advanceP $t; (· open_reads last); (· open_sub)))
theorem visitOpenIn (w : Window) (fp first last node : ℕ) (hf : 257<fp)
    (fresh : fp+96≤node) (room : node+3<w.hi) (prior : last=0 ∨ fp+96≤last ∧ last<node) :
    Top.PRule w (code ConditionProgram.openChunk) (openWrites fp last node)
      [reg 14 fp,field fp 11 node,field fp 40 0,field fp 56 first,field fp 57 last]
      ([field fp 59 node,field fp 11 (node+3),field node 0 0,field fp 57 node]++
        linkedFields fp first last node) 41 := by
  change Top.PRule w (seqs [code (SlideWorkspace.move 59 11),code (SlideWorkspace.offset 11 11 3),
    readParent 59 151,readParent 40 152,writePark 0 152,readParent 57 151,
    .ifPos 151 (code (ConditionProgram.fieldTo 0 59)) (code (SlideWorkspace.move 56 59)),
    code (SlideWorkspace.move 57 59)]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 6+(8+(3+(3+(3+(3+(9+(6+0)))))))) ?_ (by decide)
  adv (glueMove w fp 59 11 node hf (by omega) (by omega) (Top.abBelow (by omega)))
  adv (visitOffsetIn w fp 11 11 node 3 hf (by omega) (by omega) room)
  adv (read_parent_in w fp 59 node 151 hf (by omega) (Top.bitsBelow (by omega)))
  adv (read_parent_in w fp 40 0 152 hf (by omega) (Top.bitsBelow (by omega)))
  apply Top.advanceP (write_park_in w node 0 0 152 (by decide) (by omega) (by omega) (by omega))
  · change Journal.Reads _ [reg 151 node,reg 152 0]; open_reads last
  · open_sub
  adv (read_parent_in w fp 57 last 151 hf (by omega) (Top.bitsBelow (by omega)))
  apply Top.advanceP (visitLinkIn w fp first last node hf fresh (by omega) prior)
  · open_reads last
  · exact Finset.subset_union_right
  adv (glueMove w fp 57 59 node hf (by omega) (by omega) (Top.abBelow (by omega)))
  by_cases e : last=0
  all_goals simp only [linkedFields,e,ite_true,ite_false,List.cons_append,List.nil_append]
  all_goals apply Top.finishP
  all_goals slide_read_sources
  all_goals apply (park_scalar ..).mpr <;> simp [linkWrites,e,show ctl=256 from rfl] <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
