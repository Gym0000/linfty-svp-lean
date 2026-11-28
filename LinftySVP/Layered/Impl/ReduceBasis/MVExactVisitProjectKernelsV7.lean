import LinftySVP.Layered.Impl.ReduceBasis.MVExactProjectionBankV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactProjectFramesV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueProduct
import LinftySVP.Layered.Impl.ReduceBasis.KernDualFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open FasterSVP.GDD26 (FullColRank)

local macro "project_bounds" : tactic => `(tactic|
  (simp only [projectWrites,numericalBank,Face.bankArea,RegisterBounds.holes,basicWrites,planeWrites,
    copySlotWrites,SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,SlideBlock.owned,SizePass.owned,
    show ctl=256 from rfl,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico,Finset.mem_Icc] at * <;> omega))
local macro "project_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; exact fun h => (Finset.mem_sdiff.mp h).2 (by decide))
    | (apply (park_scalar ..).mpr; project_bounds)
    | (apply park_plane; intro i lo hi; project_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· project_reads); (· intro i h; project_bounds)))
theorem visitBlockIn (w : Window) {m d W} (B : Mat m d) (fp p src dst r : ℕ) (hf : 257<fp) (gap : fp+96 ≤ p)
    (input : Buffer fp p src (2*(m*d))) (output : Buffer fp p dst (2*(m*r))) (full : FullColRank B)
    (mh : m<w.hi) (dh : d<w.hi) (rh : r<w.hi) (top : SlideBlock.limit p m d r<w.hi)
    (twice : 2*r≤w.hi) (wd : Kern.Widths m W (w.env 0).width) (gram : Kern.GramWidth B W) :
    Top.PRule w (code (SlideMatrices.blockMatrix 0 1 18 40 55 19))
      (projectWrites fp p (SlideBlock.limit p m d r) dst (2*(m*r)))
      [reg 14 fp,field fp 0 m,field fp 1 d,field fp 18 src,field fp 40 0,field fp 55 r,
        field fp 19 dst,field fp 11 p,SlideMemory.basis src B] [SlideMemory.basis dst (C5.block B 0 r)]
      (SlideShort.blockFee B r) := by
  obtain ⟨⟨sh,sf⟩,se⟩ := input
  obtain ⟨⟨dstHigh,_⟩,de⟩ := output
  change src+2*(m*d) ≤ fp ∨ fp+96 ≤ src at sf
  let t := SlideBlock.target p m d
  have le : p+2*(m*d) ≤ t := by
    dsimp [t,SlideBlock.target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have bound : t+2*(m*r)=SlideBlock.limit p m d r := rfl
  have wide := Kern.wordBits' B (w.env 0).width (fun i j =>
    ⟨(gram.basis i j).num.trans wd.le,(gram.basis i j).den.trans wd.le⟩)
  have outWide := Kern.wordBits' (C5.block B 0 r) (w.env 0).width (fun i j =>
    ⟨(Kern.blockWidth gram wd.one 0 r i j).num.trans wd.le,(Kern.blockWidth gram wd.one 0 r i j).den.trans wd.le⟩)
  have kern := KernDual.reprice (block_bank B 0 r p (by omega) full)
    (block_bank_in w B 0 r p (by omega) wd gram top.le (by omega) twice)
  change Top.PRule w (seqs [code (SlideMatrices.copyMat 0 1 18 11),code (SlideWorkspace.basic 0 1 11),
    readParent 40 182,readParent 55 183,code SlideBlock.arrayCode,writeParent 42 184,
    code (SlideMatrices.copyMat 0 55 42 19)]) _ _ _ _
  apply Top.beginP
  adv (gluePlane w B fp 0 1 18 11 src p hf sh (by omega) (by omega) (by decide)
    (by decide) (Or.inr se) (by omega) (by decide) (by decide) (by decide) (by decide) mh dh (by omega) (by omega) wide)
  adv (glueBasic w fp 0 1 11 m d p hf (by omega) (by decide) (by decide) (by decide) mh dh (by omega))
  adv (read_parent_in w fp 40 0 182 hf (by omega) (Top.bitsBelow (by omega)))
  adv (read_parent_in w fp 55 r 183 hf (by omega) (Top.bitsBelow (by omega)))
  adv kern
  adv (write_parent_in w fp 42 t 184 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (gluePlane w (C5.block B 0 r) fp 0 55 42 19 t dst hf (by omega) dstHigh (by omega)
    (by decide) (by decide) (Or.inl (by omega)) (by omega) (by decide) (by decide) (by decide) (by decide) mh rh (by omega) (by omega) outWide)
  exact Top.finishP (by project_reads)

theorem visitReverseIn (w : Window) {m r W} (B : Mat m r) (fp p src dst : ℕ) (hf : 257<fp) (gap : fp+96 ≤ p)
    (input : Buffer fp p src (2*(m*r))) (output : Buffer fp p dst (2*(m*r))) (full : FullColRank B)
    (mh : m<w.hi) (rh : r<w.hi) (top : LLL.limit p m r<w.hi)
    (wd : KernDual.DualWidths B W (w.env 0).width) :
    Top.PRule w (code (SlideMatrices.dual true 0 55 19 20))
      (projectWrites fp p (SizePass.limit p m r) dst (2*(m*r)))
      [reg 14 fp,field fp 0 m,field fp 55 r,field fp 19 src,field fp 20 dst,field fp 11 p,
        SlideMemory.basis src B] [SlideMemory.basis dst (reverseDual B)] (reverseFee B) := by
  obtain ⟨⟨sh,sf⟩,se⟩ := input
  obtain ⟨⟨dstHigh,_⟩,de⟩ := output
  change src+2*(m*r) ≤ fp ∨ fp+96 ≤ src at sf
  let t := SizePass.baseR p m r
  have le : p+2*(m*r) ≤ t := (numericalRoom p m r).1
  have bound : t+2*(m*r)=SizePass.limit p m r := rfl
  have last : SizePass.limit p m r≤LLL.limit p m r := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase; omega
  have wide := Kern.wordBits' B (w.env 0).width (fun i j =>
    ⟨(wd.gram.basis i j).num.trans wd.arithmetic.le,(wd.gram.basis i j).den.trans wd.arithmetic.le⟩)
  have result := KernDual.resultWidth wd true false
  rw [SlideDual.reverse_eq] at result
  have outWide := Kern.wordBits' (reverseDual B) (w.env 0).width (fun i j => ⟨(result i j).num,(result i j).den⟩)
  have core := dual_bank_in w B false p (by omega) full top.le mh.le wd
  rw [SlideDual.reverse_eq] at core
  change Top.PRule w (seqs [code (SlideMatrices.copyMat 0 55 19 11),code (SlideWorkspace.basic 0 55 11),
    code (SlideDual.code true false),writeParent 42 173,code (SlideMatrices.copyMat 0 55 42 20)]) _ _ _ _
  apply Top.beginP
  adv (gluePlane w B fp 0 55 19 11 src p hf sh (by omega) (by omega) (by decide)
    (by decide) (Or.inr se) (by omega) (by decide) (by decide) (by decide) (by decide) mh rh (by omega) (by omega) wide)
  adv (glueBasic w fp 0 55 11 m r p hf (by omega) (by decide) (by decide) (by decide) mh rh (by omega))
  adv core
  adv (write_parent_in w fp 42 t 173 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (gluePlane w (reverseDual B) fp 0 55 42 20 t dst hf (by omega) dstHigh (by omega)
    (by decide) (by decide) (Or.inl (by omega)) (by omega) (by decide) (by decide) (by decide) (by decide) mh rh (by omega) (by omega) outWide)
  exact Top.finishP (by project_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
