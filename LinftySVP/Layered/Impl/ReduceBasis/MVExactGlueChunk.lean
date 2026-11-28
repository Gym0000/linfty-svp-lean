import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueFields

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

local macro "flat_sub" : tactic => `(tactic|
  (intro i h; simp [flatOpenWrites,itemHeadWrites,copySlotWrites,itemWrites,
    SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl] at h ⊢; omega))
local macro "flat_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; simp (config := {failIfUnchanged := false})
        [flatOpenWrites,itemHeadWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,
         SlideCopy.ctr,Port.reg,show ctl=256 from rfl] <;> omega)
    | (intro k; simp (config := {failIfUnchanged := false})
        [flatOpenWrites,itemHeadWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,
         SlideCopy.ctr,Port.reg,show ctl=256 from rfl] <;> omega)))

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold flatInputs; flat_reads); (· flat_sub)))
theorem glueFlatOpen (w : Window) (fp first dst : ℕ) (hf : 257<fp) (slots : fp+96≤w.hi)
    (link : first<w.hi) (toEnd : dst<w.hi) :
    Top.PRule w (code (seqs flatOpen)) (flatOpenWrites fp) (flatInputs fp first dst)
      (field fp 76 dst::flatState fp first dst) 21 := by
  change Top.PRule w (seqs [code (SlideWorkspace.move 76 11),code (SlideWorkspace.move 77 11),
    code (SlideWorkspace.move 78 56),readParent 78 234]) _ _ _ _
  refine Top.PFrag.fee (f := 6+(6+(6+(3+0)))) ?_ (by decide)
  apply Top.beginP
  adv₂ (glueMove w fp 76 11 dst hf (by omega) (by omega) (Top.abBelow (by omega)))
  adv₂ (glueMove w fp 77 11 dst hf (by omega) (by omega) (Top.abBelow (by omega)))
  adv₂ (glueMove w fp 78 56 first hf (by omega) (by omega) (Top.abBelow (by omega)))
  adv₂ (read_parent_in w fp 78 first 234 hf (by omega) (Top.bitsBelow (by omega)))
  exact Top.finishP (by unfold flatState flatInputs; flat_reads)

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold headArgs; flat_reads); (· flat_sub)))
theorem glueItemHead (w : Window) (fp node next src n : ℕ) (hf : 257<fp)
    (hn : fp+96≤node) (top : node+3≤w.hi) (link : next<w.hi) (start : src<w.hi)
    (count : 5*n<w.hi) :
    Top.PRule w (code (seqs itemHeadParts)) (itemHeadWrites fp)
      (headArgs fp node next src n) (headOut fp next src n) 31 := by
  change Top.PRule w (seqs [readParent 78 151,code (ConditionProgram.peek 0 230),code (ConditionProgram.peek 1 231),
    code (ConditionProgram.peek 2 232),writeParent 78 230,writeParent 65 231,writeParent 75 232,
    code (SlideWorkspace.mulSlot 71 74 75)]) _ _ _ _
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+(3+(10+0)))))))) ?_ (by decide)
  apply Top.beginP
  adv (read_parent_in w fp 78 node 151 hf (by omega) (Top.bitsBelow (by omega)))
  adv (gluePeek w node 0 next 230 (by omega) rfl (by omega) (Top.abBelow (by omega)))
  adv (gluePeek w node 1 src 231 (by omega) rfl (by omega) (Top.abBelow (by omega)))
  adv (gluePeek w node 2 n 232 (by omega) rfl (by omega) (Top.abBelow (by omega)))
  adv (write_parent_in w fp 78 next 230 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (write_parent_in w fp 65 src 231 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (write_parent_in w fp 75 n 232 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (glueFieldArithmetic w true fp 71 74 75 5 n hf (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa using count))
  exact Top.finishP (by unfold headOut headArgs; flat_reads)

set_option hygiene false in local macro "adv₃ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· flat_reads); (· flat_sub)))
theorem glueCopySlots (w : Window) {n} (x : Fin n → ℤ) (fp ns ss ts src dst : ℕ)
    (hf : 257<fp) (hs : 257<src) (hd : 257<dst) (sep : dst ≤ src ∨ src+n≤dst)
    (a : fp+ns<w.hi) (b : fp+ss<w.hi) (c : fp+ts<w.hi) (se : src+n<w.hi)
    (de : dst+n<w.hi) (words : ∀ i, bits (x i) ≤ (w.env 0).width) :
    Top.PRule w (code (SlideCopy.fromSlots ns ss ts)) (copySlotWrites dst n)
      [reg 14 fp,field fp ns n,field fp ss src,field fp ts dst,⟨src,n,x⟩]
      [⟨dst,n,x⟩] (9+SlideCopy.stepFee n) := by
  change Top.PRule w (seqs [readParent ns 161,readParent ss 164,readParent ts 166,SlideCopy.code]) _ _ _ _
  apply Top.PFrag.fee (f := 3+(3+(3+(2+(n*(4+6)+3)+0)))) _ (by simp [SlideCopy.stepFee]; omega)
  apply Top.beginP
  adv₃ (read_parent_in w fp ns n 161 hf a (Top.bitsBelow (by omega)))
  adv₃ (read_parent_in w fp ss src 164 hf b (Top.bitsBelow (by omega)))
  adv₃ (read_parent_in w fp ts dst 166 hf c (Top.bitsBelow (by omega)))
  apply Top.advanceP (Kern.copyRuleP' w x src dst (by omega) hs hd sep se.le de.le words)
  · flat_reads
  · exact Finset.subset_union_right
  exact Top.finishP (by flat_reads)

set_option hygiene false in local macro "adv₄ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold headOut itemArgs headArgs; flat_reads); (· flat_sub)))
theorem glueFlatItem (w : Window) {n} (x : Fin (5*n) → ℤ) (fp node next src dst : ℕ)
    (hf : 257<fp) (hn : fp+96≤node) (nodeEnd : node+3≤dst) (hs : fp+96 ≤ src)
    (se : src+5*n≤dst) (de : dst+5*n<w.hi) (link : next<w.hi)
    (words : ∀ i, bits (x i) ≤ (w.env 0).width) :
    Top.PRule w (code ConditionProgram.flattenItem) (itemWrites fp dst n)
      (itemArgs fp node next src dst n++[⟨src,5*n,x⟩]) (itemOut fp next dst n++[⟨dst,5*n,x⟩]) (itemFee n) := by
  let parts := itemHeadParts.map code
  have head : Top.PRule w (seqs parts) _ _ _ _ := glueItemHead w fp node next src n hf hn (by omega) link (by omega) (by omega)
  change Top.PRule w (SlideLink.before parts (.seq (code (SlideCopy.fromSlots 71 65 77))
    (seqs [code (SlideWorkspace.addSlot 77 77 71),readParent 78 234]))) _ _ _ _
  apply Top.beginP
  apply Top.advanceListP (ts := parts) head
  · unfold itemArgs headArgs; flat_reads
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  apply Top.advanceP (glueCopySlots w x fp 71 65 77 src dst hf (by omega) (by omega) (Or.inr se)
    (by omega) (by omega) (by omega) (by omega) de words)
  · unfold headOut itemArgs headArgs; flat_reads
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  adv₄ (glueFieldArithmetic w false fp 77 77 71 dst (5*n) hf (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simpa using de))
  adv₄ (read_parent_in w fp 78 next 234 hf (by omega) (Top.bitsBelow link))
  exact Top.finishP (by unfold headOut itemOut itemArgs headArgs; flat_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
