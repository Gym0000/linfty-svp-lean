import LinftySVP.Layered.Impl.ReduceBasis.MVExactNumericBankV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReceiveV3
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLCallerFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open RegisterBounds (holes)

def numericalBank := Face.bankArea \ holes
def lllWrites (fp p m d dst : ℕ) :=
  numericalBank ∪ {fp+12,fp+13,fp+42,fp+48} ∪
    Finset.Ico p (LLL.limit p m d) ∪ Finset.Ico dst (dst+2*(d*d))

local macro "lll_bounds" : tactic => `(tactic|
  (simp only [lllWrites,numericalBank,Face.bankArea,RegisterBounds.holes,
    collectWrites,planeWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,
    Port.reg,LLL.owned,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico,Finset.mem_Icc,show ctl=256 from rfl] at * <;> omega))
local macro "lll_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; exact fun h => (Finset.mem_sdiff.mp h).2 (by decide))
    | (apply (park_scalar ..).mpr; lll_bounds)
    | (apply park_plane; intro i lo hi; lll_bounds)))

def basicWrites : Finset ℕ := {155,160,161,164}

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply advance $t; (· lll_reads); (· decide)))
theorem basic_parent (fp ms ds ps m d p : ℕ) (hf : 257<fp) :
    PaidRule (code (SlideWorkspace.basic ms ds ps)) basicWrites
      [reg 14 fp,field fp ms m,field fp ds d,field fp ps p]
      [reg 160 m,reg 161 d,reg 164 p] 9 := by
  apply SlideStraightCost.paid (ok := by rfl)
  change Rule (seqs [readParent ms 160,readParent ds 161,readParent ps 164]) _ _ _
  apply beginRule
  adv₂ (read_parent fp ms m 160 hf)
  adv₂ (read_parent fp ds d 161 hf)
  adv₂ (read_parent fp ps p 164 hf)
  exact finishRule (by lll_reads)

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advancePaid $t; (· unfold basicWrites; lll_reads); (· intro i h; lll_bounds)))
theorem lll_frame_uniform {m d} (B : Mat m d) (fp p src dst ds bs os old pk : ℕ)
    (hf : 257<fp) (fpEnd : fp+96 ≤ p) (fromB : Buffer fp p src (2*(m*d)))
    (toU : Buffer fp p dst (2*(d*d))) (dim : ds<96) (out : os<96)
    (di : ds≠48 ∧ ds≠42 ∧ ds≠12 ∧ ds≠13) (bi : bs≠48)
    (oi : os≠48 ∧ os≠42 ∧ os≠12 ∧ os≠13) :
    let s := C5.lll B
    PaidRule (code (SlideMatrices.lll 0 ds bs os)) (lllWrites fp p m d dst)
      [reg 14 fp,field fp 0 m,field fp ds d,field fp bs src,field fp os dst,
        field fp 11 p,field fp 12 old,field fp 13 pk,SlideMemory.basis src B]
      [SlideMemory.change dst s.out,field fp 12 (old+s.localOps),field fp 13 (max pk s.peak)]
      (SlideLLL.arraySteps (show 257<p by omega) B+SlideLLL.wrapperFee m d) := by
  intro s
  obtain ⟨⟨sh,sf⟩,se⟩ := fromB
  obtain ⟨⟨dh,df⟩,de⟩ := toU
  simp only [SlideCalls.frameWords] at sf df
  let up := LLL.uBase p m d
  obtain ⟨bEnd,rEnd,uEnd⟩ := numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=up at rEnd
  change up+2*(d*d) ≤ LLL.limit p m d at uEnd
  have hp : 257<p := by omega
  change PaidRule (seqs [code (SlideMatrices.copyMat 0 ds bs 11),code (SlideWorkspace.basic 0 ds 11),
    code LLL.arrayCode,writeParent 42 194,code (SlideWorkspace.collect 12 13),
    code (SlideMatrices.copyMat ds ds 42 os)]) _ _ _ _
  rw [show SlideLLL.arraySteps hp B+SlideLLL.wrapperFee m d=SlideFrameCopy.copyFee (2*(m*d))+
    (9+(SlideLLL.arraySteps hp B+(3+(15+(SlideFrameCopy.copyFee (2*(d*d))+0))))) by
    unfold SlideLLL.wrapperFee; omega]
  apply startPaid
  apply advancePaid (copy_plane_uniform B fp 0 ds bs 11 src p hf sh hp (by omega) bi (by decide) (Or.inr se))
  · lll_reads
  · intro i h; lll_bounds
  apply advancePaid (basic_parent fp 0 ds 11 m d p hf)
  · lll_reads
  · intro i h; simp only [basicWrites] at h; lll_bounds
  adv (raw_lll_bank B hp)
  adv (SlideStraightCost.paid (write_parent fp 42 up 194 (by decide)) (show _=some 3 from rfl))
  adv (SlideStraightCost.paid (collect_uniform fp old pk s.localOps s.peak hf) (show _=some 15 from rfl))
  adv (copy_plane_uniform (SlideWire.changeGrid s.out) fp ds ds 42 os up dst hf (by omega) dh
    (Or.inr (by omega)) (by decide) oi.1 (Or.inl (by omega)))
  exact finishPaid (by lll_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
