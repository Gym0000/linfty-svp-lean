import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueChunk
import LinftySVP.Layered.Impl.ReduceBasis.KernCopy

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

theorem glueTwo (w : Window) (fp dst a b x y : ℕ) (hf : 257<fp) (da : fp+dst<w.hi)
    (aa : fp+a<w.hi) (ba : fp+b<w.hi) (vx : x<w.hi) (vy : y<w.hi) (len : 2*(x*y)<w.hi) :
    Top.PRule w (code (SlideWorkspace.twoWords dst a b)) {152,153,155,fp+dst}
      [reg 14 fp,field fp a x,field fp b y] [field fp dst (2*(x*y))] 11 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (two_parent fp dst a b x y hf) rfl)
  intro u h
  have right : u (fp+b)=(y:ℤ) := (scalar_holds ..).mp h.2.2.1
  let os : Ops := [.const 155 a,.add 155 14 155,.load 152 155,.const 155 b,.add 155 14 155,
    .load 153 155,.mul 152 152 153,.add 152 152 152,.const 155 dst,.add 155 14 155,.store 155 152]
  have loc (i : ℕ) : ((fp:ℤ)+i).toNat=fp+i := by omega
  have neq (i r : ℕ) (small : r≤255) : (fp+i=r)=False := eq_false (by omega)
  apply glueLinear (os := os) rfl
  simp (disch := decide) [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,
    operands,Op.eval,Finsupp.update_apply,((scalar_holds ..).mp h.1),((scalar_holds ..).mp h.2.1),right,loc,neq]
  have prod := Top.bitsBelow (w := w) (x := x*y) (by omega)
  have dbl := Top.bitsBelow (w := w) (x := x*y+x*y) (by omega)
  push_cast at prod dbl
  (repeat' apply And.intro) <;> first | assumption | window_close

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_read_fields); (· intro i h; simp at *; tauto)))
theorem glueMatrix (w : Window) (fp dst a b x y cur : ℕ) (hf : 257<fp)
    (ha : a≠50) (hb : b≠50) (hd : dst≠11) (hs : dst≠50)
    (slots : fp+96≤w.hi) (adst : dst<96) (aa : a<96) (ba : b<96)
    (vx : x<w.hi) (vy : y<w.hi) (endAt : cur+2*(x*y)<w.hi) :
    Top.PRule w (code (SlideCalls.matrix dst a b)) {152,153,155,fp+50,fp+dst,fp+11}
      [reg 14 fp,field fp a x,field fp b y,field fp 11 cur]
      [field fp dst cur,field fp 11 (cur+2*(x*y))] 27 := by
  change Top.PRule w (.seq (code (SlideWorkspace.twoWords 50 a b))
    (.seq (code (SlideWorkspace.move dst 11)) (code (SlideWorkspace.addSlot 11 11 50)))) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 11+(6+10)) ?_ (by decide)
  adv₂ (glueTwo w fp 50 a b x y hf (by omega) (by omega) (by omega) vx vy (by omega))
  adv₂ (glueMove w fp dst 11 cur hf (by omega) (by omega) (Top.abBelow (by omega)))
  apply Top.lastP (glueFieldArithmetic w false fp 11 11 50 cur (2*(x*y)) hf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by simpa using endAt))
  · glue_read_fields
  · intro i h; simp at *; tauto
  · glue_read_fields

theorem gluePlane (w : Window) {m d} (B : Mat m d) (fp ms ds ss ts src dst : ℕ)
    (hf : 257<fp) (hs : 257<src) (hd : 257<dst) (gap : src+2*(m*d)≤fp+48 ∨ fp+48<src)
    (si : ss≠48) (ti : ts≠48) (sep : dst ≤ src ∨ src+2*(m*d)≤dst)
    (slots : fp+96≤w.hi) (msl : ms<96) (dsl : ds<96) (ssl : ss<96) (tsl : ts<96)
    (mh : m<w.hi) (dh : d<w.hi) (se : src+2*(m*d)<w.hi) (de : dst+2*(m*d)<w.hi)
    (words : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width) :
    Top.PRule w (code (SlideMatrices.copyMat ms ds ss ts)) (planeWrites fp dst (2*(m*d)))
      [reg 14 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,SlideMemory.basis src B]
      [SlideMemory.basis dst B] (SlideFrameCopy.copyFee (2*(m*d))) := by
  change Top.PRule w (.seq (code (SlideWorkspace.twoWords 48 ms ds)) (code (SlideCopy.fromSlots 48 ss ts))) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 11+(9+SlideCopy.stepFee (2*(m*d)))) ?_ (by simp [SlideFrameCopy.copyFee,SlideCopy.stepFee]; omega)
  apply Top.advanceP (glueTwo w fp 48 ms ds m d hf (by omega) (by omega) (by omega) mh dh (by omega))
  · slide_read_sources
  · exact Finset.subset_union_left
  apply Top.lastP (glueCopySlots w (SlideWire.word B) fp 48 ss ts src dst hf hs hd sep (by omega)
    (by omega) (by omega) se de words)
  · change Journal.Reads _ [reg 14 fp,field fp 48 (2*(m*d)),field fp ss src,field fp ts dst,SlideMemory.basis src B]
    slide_read_sources
    all_goals first | (apply (park_scalar ..).mpr; simp <;> omega) | (apply park_plane; intro i lo hi; simp <;> omega)
  · exact Finset.subset_union_right
  · change Journal.Reads _ [⟨dst,2*(m*d),SlideWire.word B⟩]
    slide_read_sources

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_read_fields); (· decide)))
theorem glueBasic (w : Window) (fp ms ds ps m d p : ℕ) (hf : 257<fp) (slots : fp+96≤w.hi)
    (ma : ms<96) (da : ds<96) (pa : ps<96) (mh : m<w.hi) (dh : d<w.hi) (ph : p<w.hi) :
    Top.PRule w (code (SlideWorkspace.basic ms ds ps)) basicWrites
      [reg 14 fp,field fp ms m,field fp ds d,field fp ps p] [reg 160 m,reg 161 d,reg 164 p] 9 := by
  change Top.PRule w (seqs [readParent ms 160,readParent ds 161,readParent ps 164]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+0))) ?_ (by decide)
  adv (read_parent_in w fp ms m 160 hf (by omega) (Top.bitsBelow mh))
  adv (read_parent_in w fp ds d 161 hf (by omega) (Top.bitsBelow dh))
  adv (read_parent_in w fp ps p 164 hf (by omega) (Top.bitsBelow ph))
  exact Top.finishP (by glue_read_fields)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
