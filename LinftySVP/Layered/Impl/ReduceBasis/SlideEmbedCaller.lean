import LinftySVP.Layered.Impl.ReduceBasis.SlideSparseProduct
import LinftySVP.Layered.Impl.ReduceBasis.SlideBlockCaller
import LinftySVP.Layered.Impl.ReduceBasis.SlideEmbed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open FasterSVP.GDD26 (intMatrixRat)
local notation "Bank" => SlideDescriptors.bank

theorem productLayout (fp ds p d : ℕ) (hf : 257<fp) :
    Rule (SlideWorkspace.layout ds ds 11) Bank (params fp ds ds 11 d d p)
      [reg 194 (LLL.uBase p d d),reg 172 (SizePass.baseU p d d),reg 195 (LLL.vBase p d d)] := by
  apply Fragment.weaken (SlideDescriptors.layout fp ds ds 11 d d p hf) (fun _ h => params_ok.mp h)
  intro u h; simp only [known_cons,known_nil,and_true,reg,scalar_holds]
  exact ⟨h 34 _ rfl,h 12 _ rfl,h 35 _ rfl⟩

theorem productKernel {d} (U R : Change d) (fp ds p : ℕ) (hf : 257<fp) (hp : 257<p) :
    Rule (seqs [SlideWorkspace.layout ds ds 11,LLL.multiply]) (LLL.owned p d d)
      (params fp ds ds 11 d d p ++ [change (LLL.uBase p d d) U,basis (SizePass.baseU p d d) (intMatrixRat R)])
      [change (LLL.vBase p d d) (combine U R)] := by
  let xs := [change (LLL.uBase p d d) U,basis (SizePass.baseU p d d) (intMatrixRat R)]
  have h : p ≤ SizePass.baseU p d d := by
    dsimp [SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have g : SizePass.baseU p d d ≤ LLL.uBase p d d := by dsimp [LLL.uBase,SizePass.limit,SizePass.baseR]; omega
  have keep : Safe Bank xs := by
    simp only [xs,safe_cons,safe_nil,and_true]
    constructor <;> apply park_plane <;> intro i lo hi <;> simp [SlideDescriptors.bank] <;> omega
  have sub : Bank ⊆ LLL.owned p d d := by intro i hi; simp [SlideDescriptors.bank,LLL.owned] at *; omega
  have load := (SlideDescriptors.layout fp ds ds 11 d d p hf).weaken (P' := Known (params fp ds ds 11 d d p ++ xs))
    (fun _ pre => params_ok.mp ((known_append _ _ _).mp pre).1) (fun _ => id)
  apply Fragment.seq (SlideCount.retain load sub (fun _ _ pre fr desc =>
    And.intro desc (transport keep fr ((known_append _ _ _).mp pre).2)))
  apply Fragment.seq (g := SlideSwitch.skip _ _)
  apply Fragment.weaken (SlideProduct.dense U R hp)
  · intro u pre; exact ⟨pre.1,pre.2.1,pre.2.2.1⟩
  · intro _ res; exact ⟨res,trivial⟩

theorem embedRegs {n} (d start : ℕ) (V : Change n) (src dst : ℕ) (hs : 257<src) (hd : 257<dst)
    (sep : src+2*(n*n) ≤ dst ∨ dst+2*(d*d) ≤ src) :
    Rule SlideMatrices.embedCode (SlideFrameCopy.external dst (2*(d*d)))
      [reg 160 d,reg 161 d,reg 164 src,reg 166 dst,reg 167 start,reg 168 n,change src V]
      [basis dst (intMatrixRat (embed (d := d) start V))] := by
  have f := (SlideEmbed.run (d := d) start V src dst hd).weaken
    (P' := Known [reg 160 d,reg 161 d,reg 164 src,reg 166 dst,reg 167 start,reg 168 n,change src V]) (by
      intro u pre; simp only [known_cons,known_nil,and_true,reg,scalar_holds,change,basis_holds] at pre
      obtain ⟨r,c,b,o,s,n,words⟩ := pre
      exact ⟨r,c,b,o,s,n,hs,hd,sep,fun i j => (SlideWire.toPairs _ _ u words j i).num.trans (Rat.num_intCast _)⟩)
    (Q' := Known [basis dst (intMatrixRat (embed (d := d) start V))])
    (fun v grid => ⟨SlideWire.fromPairs _ _ v grid,trivial⟩)
  apply SlideCount.retain f _ (fun _ _ _ _ h => h)
  intro i hi; simp [SlidePlane.region,SlidePlane.table,SlidePlane.locals,SlideCount.scratch,
    SlideMatrices.row,SlideMatrices.col,Port.reg,SlideFrameCopy.external,show ctl=256 from rfl] at *; omega

def productArea (fp p d dst : ℕ) :=
  Bank ∪ {fp+42,fp+43,fp+44,fp+48} ∪ Finset.Ico p (LLL.limit p d d) ∪ Finset.Ico dst (dst+2*(d*d))

macro "slide_product_bounds" : tactic => `(tactic|
  (simp only [productArea,LLL.owned,SlideFrameCopy.external,copyWrites,fieldWrites,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc] at * <;> omega))
macro "slide_product_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; slide_product_bounds)
    | (apply park_plane; intro _ _ _; slide_product_bounds)))
macro "slide_product_step " t:term : tactic => `(tactic|
  (apply $t; (· slide_product_reads); (· intro _ _; slide_product_bounds)))

theorem embedFrame {d n} (U : Change d) (V : Change n) (fp p up vp dst ds us ss ls vs os start : ℕ)
    (hf : 257<fp) (fe : fp+96 ≤ p) (u : Buffer fp p up (2*(d*d))) (v : Buffer fp p vp (2*(n*n)))
    (out : Buffer fp p dst (2*(d*d))) (hd : ds<42) (hu : us<42) (hs : ss<42) (hl : ls<42) (hv : vs<42) (ho : os<42) :
    Rule (SlideMatrices.embedCombine ds us ss ls vs os) (productArea fp p d dst)
      [reg 3 fp,field fp ds d,field fp us up,field fp ss start,field fp ls n,field fp vs vp,field fp os dst,
        field fp 11 p,change up U,change vp V] [change dst (combine U (embed start V))] := by
  obtain ⟨⟨uh,uf⟩,ue⟩ := u
  obtain ⟨⟨vh,vf⟩,ve⟩ := v
  obtain ⟨⟨dh,-⟩,de⟩ := out
  change vp+2*(n*n) ≤ fp ∨ fp+96 ≤ vp at vf
  change up+2*(d*d) ≤ fp ∨ fp+96 ≤ up at uf
  let a := LLL.uBase p d d
  let b := SizePass.baseU p d d
  let c := LLL.vBase p d d
  have pb : p ≤ b := by dsimp [b,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have ba : b+2*(d*d) ≤ a := by dsimp [b,a,LLL.uBase,SizePass.limit,SizePass.baseR]; omega
  have ac : a+2*(d*d)=c := rfl
  have ca : c+2*(d*d) ≤ LLL.limit p d d := by dsimp [c,LLL.limit,LLL.cacheBase]; omega
  apply beginRule
  slide_product_step advance (productLayout fp ds p d hf)
  slide_product_step advance (store fp 42 a 194 (by decide))
  slide_product_step advance (store fp 43 b 172 (by decide))
  slide_product_step advance (store fp 44 c 195 (by decide))
  slide_product_step advance (copyPlane (SlideWire.changeGrid U) fp ds ds us 42 up a hf uh (by omega) (by omega) (by omega) (by decide) (Or.inr (by omega)))
  slide_product_step advance (basicRegs fp ds ds vs d d vp hf)
  slide_product_step advance (loadField fp ss start 167 hf)
  slide_product_step advance (loadField fp ls n 168 hf)
  slide_product_step advance (loadField fp 43 b 166 hf)
  slide_product_step advance (embedRegs d start V vp b vh (by omega) (Or.inl (by omega)))
  slide_product_step advanceList (productKernel U (embed (d := d) start V) fp ds p hf (by omega))
  slide_product_step advance (copyPlane (SlideWire.changeGrid (combine U (embed start V))) fp ds ds 44 os c dst hf (by omega) dh
    (by omega) (by decide) (by omega) (Or.inl (by omega)))
  exact finishRule (by slide_product_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
