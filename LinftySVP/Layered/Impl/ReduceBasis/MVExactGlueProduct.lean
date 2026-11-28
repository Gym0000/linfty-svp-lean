import LinftySVP.Layered.Impl.ReduceBasis.MVExactGluePlanes

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open RegisterBounds (holes)
open FasterSVP.GDD26 (intMatrixRat)

theorem glueLayout (w : Window) (fp ms ds ps m d p : ℕ) (hf : 257<fp) (hp : 257<p)
    (slots : fp+96≤w.hi) (ma : ms<96) (da : ds<96) (pa : ps<96)
    (mh : m<w.hi) (dh : d<w.hi) (ph : p<w.hi) (limit : LLL.limit p m d ≤ w.hi) :
    Top.PRule w (code (SlideWorkspace.layout ms ds ps)) numericalBank
      [reg 14 fp,field fp ms m,field fp ds d,field fp ps p]
      [reg 194 (LLL.uBase p m d),reg 173 (SizePass.baseR p m d)] 38 := by
  apply ShortPage.recoverPaid (layout_parent fp ms ds ps m d p hf hp)
  intro u h
  obtain ⟨v,i,a,_,_,o⟩ := glueBasic w fp ms ds ps m d p hf slots ma da pa mh dh ph u h
  obtain ⟨z,j,b,_,_,_⟩ := Kern.prepareP w p m d hp limit v
    ⟨(scalar_holds ..).mp o.1,(scalar_holds ..).mp o.2.1,(scalar_holds ..).mp o.2.2.1⟩
  exact ⟨z,_,a.seq b⟩

theorem glueProduct (w : Window) {m d W} (fp ms ds p : ℕ) (B : Mat m d) (U : Change d)
    (hf : 257<fp) (hp : 257<p) (slots : fp+96≤w.hi) (ma : ms<96) (da : ds<96)
    (mh : m<w.hi) (dh : d<w.hi) (ph : p<w.hi) (pos : 0<d)
    (wi : ∀ i j, Rational.Width (B i j) W) (wu : ∀ i j, Rational.Width (U i j : ℚ) W)
    (dot : 1+d*(2*W+1) ≤ (w.env 0).width)
    (wa : ∀ i j, Rational.Width (applyChange B U i j) (w.env 0).width)
    (limit : LLL.limit p m d ≤ w.hi) :
    Top.PRule w (seqs [code (SlideWorkspace.layout ms ds 11),SlideApply.code]) (LLL.owned p m d \ holes)
      (productInputs fp ms ds p B U) [SlideMemory.basis (SizePass.baseR p m d) (applyChange B U)]
      (38+(SlideApply.productFee m d (width B+width (intMatrixRat U))+0)) := by
  apply ShortPage.recoverPaid (product_parent fp ms ds p B U hf hp)
  intro u h
  obtain ⟨v,i,a,_,fr,o⟩ := glueBasic w fp ms ds 11 m d p hf slots ma da (by decide) mh dh ph u
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,trivial⟩
  obtain ⟨y,j,b,_,fy,desc⟩ := Kern.prepareP w p m d hp limit v
    ⟨(scalar_holds ..).mp o.1,(scalar_holds ..).mp o.2.1,(scalar_holds ..).mp o.2.2.1⟩
  have high := numericalRoom p m d
  have keep (i : ℕ) (hi : 257 < i) : y i=u i :=
    (fy i (by simp [SlideDescriptors.bank]; omega)).trans (fr i (by simp [basicWrites]; omega))
  obtain ⟨z,k,c,_,_,_⟩ := Kern.applyKernelP w B U p W hp pos wi wu dot wa limit y
    ⟨desc,fun i => (keep _ (by omega)).trans (h.2.2.2.2.1 i),
      fun i => (keep _ (by omega)).trans (h.2.2.2.2.2.1 i)⟩
  exact ⟨z,_,(a.seq b).seq (c.seq (Steps.skip w z))⟩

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
  `(tactic| (apply Top.advanceP $t; (· unfold applyArgs; product_reads); (· intro i h; product_bounds)))
theorem glueApply (w : Window) {m d W} (a : MatrixRoom m d) (ds bs us os : ℕ) (B : Mat m d) (U : Change d)
    (hd : ds<42 ∨ ds=55) (hb : bs<42) (hu : us<42) (ho : os<42)
    (mh : m<w.hi) (dh : d<w.hi) (pos : 0<d) (lim : LLL.limit a.p m d<w.hi)
    (wi : ∀ i j, Rational.Width (B i j) W) (wu : ∀ i j, Rational.Width (U i j : ℚ) W)
    (dot : 1+d*(2*W+1) ≤ (w.env 0).width)
    (wa : ∀ i j, Rational.Width (applyChange B U i j) (w.env 0).width) :
    Top.PRule w (code (SlideMatrices.applyChange 0 ds bs us os)) (productWrites a)
      (applyArgs a ds bs us os B U) [SlideMemory.basis a.out (applyChange B U)]
      (applyFee m d (width B+width (intMatrixRat U))) := by
  rcases a with ⟨fp,bp,uc,out,work,hf,fpEnd,⟨bh,bFrame⟩,⟨uh,uFrame⟩,⟨oh,_⟩,be,ue,oe⟩
  simp only [SlideCalls.frameWords] at fpEnd bFrame uFrame
  change LLL.limit work m d<w.hi at lim
  have wide := Nat.le_mul_of_pos_left (2*W+1) pos
  obtain ⟨pe,re,top⟩ := numericalRoom work m d
  let up := LLL.uBase work m d
  let rp := SizePass.baseR work m d
  change work+2*(m*d) ≤ rp at pe
  change rp+2*(m*d)=up at re
  change up+2*(d*d) ≤ LLL.limit work m d at top
  have slots : fp+96≤w.hi := by omega
  change Top.PRule w (seqs [code (SlideWorkspace.layout 0 ds 11),writeParent 42 194,writeParent 43 173,
    code (SlideMatrices.copyMat 0 ds bs 11),code (SlideMatrices.copyMat ds ds us 42),
    code (SlideWorkspace.layout 0 ds 11),SlideApply.code,code (SlideMatrices.copyMat 0 ds 43 os)]) _ _ _ _
  apply Top.beginP
  adv (glueLayout w fp 0 ds 11 m d work hf (by omega) slots (by decide) (by omega) (by decide) mh dh (by omega) lim.le)
  adv (write_parent_in w fp 42 up 194 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (write_parent_in w fp 43 rp 173 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (gluePlane w B fp 0 ds bs 11 bp work hf bh (by omega) (by omega) (by omega) (by decide) (Or.inr be)
    slots (by decide) (by omega) (by omega) (by decide) mh dh (by omega) (by omega) (Kern.wordBits' B _
      (fun i j => ⟨(wi i j).num.trans (by omega),(wi i j).den.trans (by omega)⟩)))
  adv (gluePlane w (SlideWire.changeGrid U) fp ds ds us 42 uc up hf uh
    (by omega) (by omega) (by omega) (by decide) (Or.inr (by omega)) slots (by omega) (by omega) (by omega) (by decide) dh dh (by omega) (by omega)
    (Kern.wordBits' _ _ (fun i j => ⟨(wu j i).num.trans (by omega),(wu j i).den.trans (by omega)⟩)))
  apply Top.advanceListP (ts := [code (SlideWorkspace.layout 0 ds 11),SlideApply.code])
    (glueProduct w fp 0 ds work B U hf (by omega) slots (by decide) (by omega) mh dh (by omega) pos wi wu dot wa lim.le)
  · unfold productInputs applyArgs; product_reads
  · intro i h; product_bounds
  adv (gluePlane w (C5.applyChange B U) fp 0 ds 43 os rp out hf
    (by omega) oh (by omega) (by decide) (by omega) (Or.inl (by omega)) slots (by decide) (by omega) (by decide) (by omega) mh dh (by omega) (by omega)
    (Kern.wordBits' _ _ (fun i j => ⟨(wa i j).num,(wa i j).den⟩)))
  exact Top.finishP (by product_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
