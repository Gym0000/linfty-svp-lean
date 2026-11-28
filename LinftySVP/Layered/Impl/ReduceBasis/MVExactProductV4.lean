import LinftySVP.Layered.Impl.ReduceBasis.MVExactOperandBanksV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open RegisterBounds (holes)
open FasterSVP.GDD26 (intMatrixRat)

theorem paid_relink {a b D P Q k} (h : Grid.Link.Equiv a b) (f : Paid a D P Q k) :
    Paid b D P Q k := by
  obtain ⟨bd,run⟩ := f
  refine ⟨bd,fun w fit u pre => ?_⟩
  obtain ⟨v,j,st,fund,fr,out⟩ := run w fit u pre
  exact ⟨v,j,Grid.Link.steps h st,fund,fr,out⟩

def productInputs {m d} (fp ms ds p : ℕ) (B : Mat m d) (U : Change d) :=
  [reg 14 fp,field fp ms m,field fp ds d,field fp 11 p,SlideMemory.basis p B,SlideMemory.change (LLL.uBase p m d) U]

theorem product_parent {m d} (fp ms ds p : ℕ) (B : Mat m d) (U : Change d) (hf : 257<fp) (hp : 257<p) :
    PaidRule (seqs [code (SlideWorkspace.layout ms ds 11),SlideApply.code])
      (LLL.owned p m d \ holes) (productInputs fp ms ds p B U)
      [SlideMemory.basis (SizePass.baseR p m d) (C5.applyChange B U)]
      (38+(SlideApply.productFee m d (width B+width (intMatrixRat U))+0)) := by
  let f := code (SlideWorkspace.basic ms ds 11)
  let E := LLL.owned p m d \ holes
  obtain ⟨_,rEnd,_⟩ := numericalRoom p m d
  have first : PaidRule f E (productInputs fp ms ds p B U) (copiedOperands B U p) 9 := by
    apply SlideInstall.keepPaid (basic_parent fp ms ds 11 m d p hf)
    · exact (by decide : basicWrites ⊆ Finset.Icc 10 256 \ holes).trans (fun _ h =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩)
    · intro u h; exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,trivial⟩
    · intro u v h fr out
      obtain ⟨a,b,c,_⟩ := out
      refine ⟨a,b,c,?_,?_,trivial⟩
      · intro i; exact (fr (p+i.val) (by simp [basicWrites]; omega)).trans (h.2.2.2.2.1 i)
      · intro i; exact (fr (LLL.uBase p m d+i.val) (by simp [basicWrites]; omega)).trans (h.2.2.2.2.2.1 i)
  have eq : Grid.Link.Equiv (.seq f (.seq LLL.prepare SlideApply.code))
      (seqs [code (SlideWorkspace.layout ms ds 11),SlideApply.code]) := by
    change Grid.Link.Equiv _ (.seq (.seq f LLL.prepare) (.seq SlideApply.code .skip))
    intro pc
    simp only [Grid.Link.fragment_seq,Grid.Link.size_seq,Grid.Link.fragment_skip,
      List.append_nil,List.append_assoc,Nat.add_assoc]
  exact (paid_relink eq (first.seq (product_bank B U hp))).widen (fun _ h => h) (fun _ h => h) (by omega)

def productWrites {m d} (a : MatrixRoom m d) :=
  numericalBank ∪ {a.fp+42,a.fp+43,a.fp+48} ∪ Finset.Ico a.p (LLL.limit a.p m d) ∪
    Finset.Ico a.out (a.out+2*(m*d))

def applyArgs {m d} (a : MatrixRoom m d) (ds bs us os : ℕ) (B : Mat m d) (U : Change d) :=
  [reg 14 a.fp,field a.fp 0 m,field a.fp ds d,field a.fp bs a.b,field a.fp us a.u,
    field a.fp os a.out,field a.fp 11 a.p,SlideMemory.basis a.b B,SlideMemory.change a.u U]

local macro "product_bounds" : tactic => `(tactic|
  (simp only [productWrites,numericalBank,Face.bankArea,RegisterBounds.holes,LLL.owned,planeWrites,
    copySlotWrites,SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl,
    Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc] at * <;> omega))
local macro "product_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; exact fun h => (Finset.mem_sdiff.mp h).2 (by decide))
    | (apply (park_scalar ..).mpr; product_bounds)
    | (apply park_plane; intro i lo hi; product_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advancePaid $t; (· unfold applyArgs; product_reads); (· intro i h; product_bounds)))
/-- The exact and conditioner callers use the same transpose-stored change.
The descending rank may be stored in 55 outside the numerical frame fields. -/
theorem apply_parent {m d} (a : MatrixRoom m d) (ds bs us os : ℕ) (B : Mat m d) (U : Change d)
    (hd : ds<42 ∨ ds=55) (hb : bs<42) (hu : us<42) (ho : os<42) :
    PaidRule (code (SlideMatrices.applyChange 0 ds bs us os)) (productWrites a)
      (applyArgs a ds bs us os B U) [SlideMemory.basis a.out (C5.applyChange B U)]
      (applyFee m d (width B+width (intMatrixRat U))) := by
  rcases a with ⟨fp,bp,uc,out,work,hf,fpEnd,⟨bh,bFrame⟩,⟨uh,uFrame⟩,⟨oh,_⟩,be,ue,oe⟩
  simp only [SlideCalls.frameWords] at fpEnd bFrame uFrame
  obtain ⟨pe,re,top⟩ := numericalRoom work m d
  let up := LLL.uBase work m d
  let rp := SizePass.baseR work m d
  change work+2*(m*d) ≤ rp at pe
  change rp+2*(m*d)=up at re
  change up+2*(d*d) ≤ LLL.limit work m d at top
  change PaidRule (seqs [code (SlideWorkspace.layout 0 ds 11),writeParent 42 194,writeParent 43 173,
    code (SlideMatrices.copyMat 0 ds bs 11),code (SlideMatrices.copyMat ds ds us 42),
    code (SlideWorkspace.layout 0 ds 11),SlideApply.code,code (SlideMatrices.copyMat 0 ds 43 os)]) _ _ _ _
  apply startPaid
  adv (layout_parent fp 0 ds 11 m d work hf (by omega))
  adv (SlideStraightCost.paid (write_parent fp 42 up 194 (by decide)) (show _=some 3 from rfl))
  adv (SlideStraightCost.paid (write_parent fp 43 rp 173 (by decide)) (show _=some 3 from rfl))
  adv (copy_plane_uniform B fp 0 ds bs 11 bp work hf bh (by omega) (by omega) (by omega) (by decide) (Or.inr be))
  adv (copy_plane_uniform (SlideWire.changeGrid U) fp ds ds us 42 uc up hf uh
    (by omega) (by omega) (by omega) (by decide) (Or.inr (by omega)))
  apply advancePaidList (product_parent fp 0 ds work B U hf (by omega))
  · unfold productInputs applyArgs; product_reads
  · intro i h; product_bounds
  adv (copy_plane_uniform (C5.applyChange B U) fp 0 ds 43 os rp out hf
    (by omega) oh (by omega) (by decide) (by omega) (Or.inl (by omega)))
  exact finishPaid (by product_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
