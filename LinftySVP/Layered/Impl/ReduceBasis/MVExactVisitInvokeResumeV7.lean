import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInvokePrepareV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueControls

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def visitRestoreArea : Finset ℕ := {155,15,16,17,18,19,24}

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold visitSavedFields; glue_read_fields); (· decide)))
private theorem restoreVisitControls (w : Window) (q : ℕ) (hq : 257<q) (room : q+96<w.hi) :
    Top.PRule w (code SlideCalls.restore) visitRestoreArea (reg 14 q::visitSavedFields q)
      [reg 15 0,reg 16 0,reg 17 0,reg 18 0,reg 19 0,reg 24 0] 18 := by
  change Top.PRule w (seqs [readParent 81 15,readParent 82 16,readParent 83 17,readParent 84 18,
    readParent 85 19,readParent 86 24]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+0)))))) ?_ (by decide)
  adv₂ (read_parent_in w q 81 0 15 hq (by omega) (Top.bitsBelow (by omega)))
  adv₂ (read_parent_in w q 82 0 16 hq (by omega) (Top.bitsBelow (by omega)))
  adv₂ (read_parent_in w q 83 0 17 hq (by omega) (Top.bitsBelow (by omega)))
  adv₂ (read_parent_in w q 84 0 18 hq (by omega) (Top.bitsBelow (by omega)))
  adv₂ (read_parent_in w q 85 0 19 hq (by omega) (Top.bitsBelow (by omega)))
  adv₂ (read_parent_in w q 86 0 24 hq (by omega) (Top.bitsBelow (by omega)))
  exact Top.finishP (by glue_read_fields)

def visitInvokeResumeArea (fp : ℕ) := Face.bankArea ∪ Finset.Ico (fp+12) (fp+17)
def visitInvokeReturnInput (fp q old pk ops peak dir dataP count : ℕ) :=
  [reg 14 q,field q 80 fp,field fp 12 old,field fp 13 pk,field q 12 ops,field q 13 peak,
   field q 14 dir,field q 15 dataP,field q 16 count,field q 17 0]++visitSavedFields q

def visitInvokeResumed (fp old pk ops peak dir dataP count : ℕ) :=
  initialControls fp++[field fp 12 (old+ops),field fp 13 (max pk peak),field fp 14 dir,field fp 15 dataP,field fp 16 count]

local macro "resume_reads" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [visitInvokeReturnInput,visitInvokeResumed,visitSavedFields,initialControls,
    List.cons_append,List.nil_append]
   slide_read_sources; all_goals apply (park_scalar ..).mpr <;>
     simp [visitRestoreArea,collectWrites,show ctl=256 from rfl] <;> omega))
local macro "resume_sub" : tactic => `(tactic|
  (intro i hi; simp [visitInvokeResumeArea,Face.bankArea,visitRestoreArea,collectWrites,show ctl=256 from rfl] at hi ⊢ <;> omega))

set_option hygiene false in local macro "adv " t:term : tactic => `(tactic| (apply Top.advanceP $t; (· resume_reads); (· resume_sub)))
theorem visitInvokeResume (w : Window) (fp q old pk ops peak dir dataP count : ℕ) (hf : 257<fp)
    (sep : fp+96≤q) (room : q+96<w.hi) (ih : dir<w.hi) (wh : dataP<w.hi) (ch : count<w.hi)
    (bill : (old+ops).size≤(w.env 0).width) (maxW : (max pk peak).size≤(w.env 0).width) :
    Top.PRule w (code (seqs (SlideInvoke.resumeTexts false))) (visitInvokeResumeArea fp)
      (visitInvokeReturnInput fp q old pk ops peak dir dataP count)
      (visitInvokeResumed fp old pk ops peak dir dataP count) 63 := by
  change Top.PRule w (seqs [readParent 12 216,readParent 13 217,readParent 14 230,readParent 15 231,
    readParent 16 232,readParent 17 233,code SlideCalls.restore,readParent 80 14,writeParent 14 230,
    writeParent 15 231,writeParent 16 232,code (SlideWorkspace.collect 12 13),.skip]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+(18+(3+(3+(3+(3+(15+(0+0))))))))))))) ?_ (by decide)
  adv (read_parent_in w q 12 ops 216 (by omega) (by omega) (Kern.bits_nat ((Nat.size_le_size (Nat.le_add_left ops old)).trans bill)))
  adv (read_parent_in w q 13 peak 217 (by omega) (by omega) (Kern.bits_nat ((Nat.size_le_size (le_max_right pk peak)).trans maxW)))
  adv (read_parent_in w q 14 dir 230 (by omega) (by omega) (Top.bitsBelow ih))
  adv (read_parent_in w q 15 dataP 231 (by omega) (by omega) (Top.bitsBelow wh))
  adv (read_parent_in w q 16 count 232 (by omega) (by omega) (Top.bitsBelow ch))
  adv (read_parent_in w q 17 0 233 (by omega) (by omega) (Top.bitsBelow (by omega)))
  adv (restoreVisitControls w q (by omega) room)
  adv (read_parent_in w q 80 fp 14 (by omega) (by omega) (Top.bitsBelow (by omega)))
  adv (write_parent_in w fp 14 dir 230 (by decide) hf (by omega) (Top.bitsBelow ih))
  adv (write_parent_in w fp 15 dataP 231 (by decide) hf (by omega) (Top.bitsBelow wh))
  adv (write_parent_in w fp 16 count 232 (by decide) hf (by omega) (Top.bitsBelow ch))
  adv (glueCollect w fp old pk ops peak hf (by omega) bill maxW)
  intro u h
  exact ⟨u,0,(Steps.skip w u).seq (Steps.skip w u),le_rfl,SameOutside.refl _ _,Journal.read h (by resume_reads)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
